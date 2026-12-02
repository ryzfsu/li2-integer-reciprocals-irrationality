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
def q11EdgeS001G015082P02U : Rat := ((9526101960948560492941 : Rat) / 5009071115120639045000)
def q11EdgeS001G015082P02LogArgument : Rat := ((90984467744408725622289919537488472910829481 : Rat) / 25090793436335922336315924129178512025000000)
def q11EdgeS001G015082P02AtanArgument : Rat := ((9526101960948560492941 : Rat) / 487697830650000000000)
theorem q11EdgeS001G015082P02U_exact : q11EdgeS001G015082X - pinnedEdge 2 = q11EdgeS001G015082P02U := by
  have hBridge1 : q11EdgeS001G015082X = N3.frac (12030637518508880015441) (5009071115120639045000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030637518508880015441 : Int) * 32 - (16 : Int) * 5009071115120639045000) * (5009071115120639045000 : Int) = (9526101960948560492941 : Int) * 5009071115120639045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G015082X - pinnedEdge 2) = N3.frac (9526101960948560492941) (5009071115120639045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G015082P02U = N3.frac (9526101960948560492941) (5009071115120639045000) := rfl
  have hInt9 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9526101960948560492941 : Int) * 5009071115120639045000 = (9526101960948560492941 : Int) * 5009071115120639045000 := rfl
  have hBridge12 : (q11EdgeS001G015082X - pinnedEdge 2) = q11EdgeS001G015082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G015082P02LogArgument_exact : q11EdgeS001G015082P02U ^ 2 + q11EdgeS001G015082Y ^ 2 = q11EdgeS001G015082P02LogArgument := by
  have hBridge1 : q11EdgeS001G015082P02U = N3.frac (9526101960948560492941) (5009071115120639045000) := rfl
  have hInt2 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9526101960948560492941 : Int) * (9526101960948560492941 : Int) * (25090793436335922336315924129178512025000000 : Int) = (90746618570388009542867419537488472910829481 : Int) * 5009071115120639045000 * 5009071115120639045000 := rfl
  have hBridge6 : (q11EdgeS001G015082P02U * q11EdgeS001G015082P02U) = N3.frac (90746618570388009542867419537488472910829481) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P02U ^ 2) = (q11EdgeS001G015082P02U * q11EdgeS001G015082P02U) := pow_two q11EdgeS001G015082P02U
  have hBridge8 : (q11EdgeS001G015082P02U ^ 2) = N3.frac (90746618570388009542867419537488472910829481) (25090793436335922336315924129178512025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90746618570388009542867419537488472910829481 : Int) * 1003631737453436893452636965167140481 + (9513966960828643176900000000000000 : Int) * 25090793436335922336315924129178512025000000) * (25090793436335922336315924129178512025000000 : Int) = (90984467744408725622289919537488472910829481 : Int) * 25090793436335922336315924129178512025000000 * 1003631737453436893452636965167140481 := rfl
  have hBridge21 : ((q11EdgeS001G015082P02U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = N3.frac (90984467744408725622289919537488472910829481) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G015082P02LogArgument = N3.frac (90984467744408725622289919537488472910829481) (25090793436335922336315924129178512025000000) := rfl
  have hInt23 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90984467744408725622289919537488472910829481 : Int) * 25090793436335922336315924129178512025000000 = (90984467744408725622289919537488472910829481 : Int) * 25090793436335922336315924129178512025000000 := rfl
  have hBridge26 : ((q11EdgeS001G015082P02U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = q11EdgeS001G015082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G015082P02AtanArgument_exact : q11EdgeS001G015082P02U / q11EdgeS001G015082Y = q11EdgeS001G015082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G015082P02U = N3.frac (9526101960948560492941) (5009071115120639045000) := rfl
  have hBridge2 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (97539566130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9526101960948560492941 : Int) * 1001814223024127809 * (487697830650000000000 : Int) = (9526101960948560492941 : Int) * 5009071115120639045000 * (97539566130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G015082P02U / q11EdgeS001G015082Y) = N3.frac (9526101960948560492941) (487697830650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G015082P02AtanArgument = N3.frac (9526101960948560492941) (487697830650000000000) := rfl
  have hInt10 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9526101960948560492941 : Int) * 487697830650000000000 = (9526101960948560492941 : Int) * 487697830650000000000 := rfl
  have hBridge13 : (q11EdgeS001G015082P02U / q11EdgeS001G015082Y) = q11EdgeS001G015082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G015082P02LogK : Int := 2
def q11EdgeS001G015082P02LogDown : Rat := ((996764814211 : Rat) / 1099511627776)
def q11EdgeS001G015082P02LogUp : Rat := ((249191203553 : Rat) / 274877906944)
def q11EdgeS001G015082P02LogY : Rat := ((-102746813565 : Rat) / 2096276441987)
theorem q11EdgeS001G015082P02LogK_exact : logRed q11EdgeS001G015082P02LogArgument = q11EdgeS001G015082P02LogK := by
  have hBridge1 : q11EdgeS001G015082P02LogArgument = N3.frac (90984467744408725622289919537488472910829481) (25090793436335922336315924129178512025000000) := rfl
  have hInt2 : (25090793436335922336315924129178512025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4519890900397404304494716869581000849208921 : Int) * 90984467744408725622289919537488472910829481 + (-16390070281313058164036487694638140748862431 : Int) * 25090793436335922336315924129178512025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G015082P02LogArgument.num = (90984467744408725622289919537488472910829481 : Int) ∧ q11EdgeS001G015082P02LogArgument.den = (25090793436335922336315924129178512025000000 : Nat) := N3.canonical hInt2 (4519890900397404304494716869581000849208921) (-16390070281313058164036487694638140748862431) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 90984467744408725622289919537488472910829481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (90984467744408725622289919537488472910829481 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 90984467744408725622289919537488472910829481 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25090793436335922336315924129178512025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25090793436335922336315924129178512025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25090793436335922336315924129178512025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100363173745343689345263696516714048100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90984467744408725622289919537488472910829481 : Int) * 1 * (100363173745343689345263696516714048100000000 : Int) = (90984467744408725622289919537488472910829481 : Int) * 25090793436335922336315924129178512025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G015082P02LogArgument / pow2z (2 : Int)) = N3.frac (90984467744408725622289919537488472910829481) (100363173745343689345263696516714048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100363173745343689345263696516714048100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100363173745343689345263696516714048099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (90984467744408725622289919537488472910829481 : Int) * 3 ≤ (4 : Int) * 100363173745343689345263696516714048100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128499291748148580514185027454390773667511557 rfl
  have hBridge42 : (q11EdgeS001G015082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100363173745343689345263696516714048100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100363173745343689345263696516714048099999999 rfl
  have hInt45 : (2 : Int) * 100363173745343689345263696516714048100000000 ≤ (90984467744408725622289919537488472910829481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72227055742538798176342365579037322532488443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G015082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G015082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G015082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 90984467744408725622289919537488472910829481 : Int) - (Nat.log2 25090793436335922336315924129178512025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G015082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G015082P02LogDown_exact : rdn (q11EdgeS001G015082P02LogArgument / pow2z q11EdgeS001G015082P02LogK) = q11EdgeS001G015082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G015082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G015082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P02LogArgument = N3.frac (90984467744408725622289919537488472910829481) (25090793436335922336315924129178512025000000) := rfl
  have hInt10 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100363173745343689345263696516714048100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90984467744408725622289919537488472910829481 : Int) * 1 * (100363173745343689345263696516714048100000000 : Int) = (90984467744408725622289919537488472910829481 : Int) * 25090793436335922336315924129178512025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P02LogArgument / pow2z q11EdgeS001G015082P02LogK) = N3.frac (90984467744408725622289919537488472910829481) (100363173745343689345263696516714048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100363173745343689345263696516714048100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (996764814211 : Int) * 100363173745343689345263696516714048100000000 ≤ (90984467744408725622289919537488472910829481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83989495048679287974449894412386003579264256 rfl
  have hInt18 : (90984467744408725622289919537488472910829481 : Int) * 1099511627776 < ((996764814211 : Int)+1) * 100363173745343689345263696516714048100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16373678696664401370813802104328044520735743 rfl
  have hBridge19 : (rdn (q11EdgeS001G015082P02LogArgument / pow2z q11EdgeS001G015082P02LogK)) = N3.frac (996764814211) 1099511627776 := root129_rdn_cert (996764814211 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082P02LogDown = N3.frac (996764814211) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996764814211 : Int) * 1099511627776 = (996764814211 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G015082P02LogArgument / pow2z q11EdgeS001G015082P02LogK)) = q11EdgeS001G015082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082P02LogUp_exact : rup (q11EdgeS001G015082P02LogArgument / pow2z q11EdgeS001G015082P02LogK) = q11EdgeS001G015082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G015082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G015082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P02LogArgument = N3.frac (90984467744408725622289919537488472910829481) (25090793436335922336315924129178512025000000) := rfl
  have hInt10 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100363173745343689345263696516714048100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90984467744408725622289919537488472910829481 : Int) * 1 * (100363173745343689345263696516714048100000000 : Int) = (90984467744408725622289919537488472910829481 : Int) * 25090793436335922336315924129178512025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P02LogArgument / pow2z q11EdgeS001G015082P02LogK) = N3.frac (90984467744408725622289919537488472910829481) (100363173745343689345263696516714048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100363173745343689345263696516714048100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((996764814212 : Int)-1) * 100363173745343689345263696516714048100000000 < (90984467744408725622289919537488472910829481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83989495048679287974449894412386003579264255 rfl
  have hInt18 : (90984467744408725622289919537488472910829481 : Int) * 1099511627776 ≤ (996764814212 : Int) * 100363173745343689345263696516714048100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16373678696664401370813802104328044520735744 rfl
  have hBridge19 : (rup (q11EdgeS001G015082P02LogArgument / pow2z q11EdgeS001G015082P02LogK)) = N3.frac (996764814212) 1099511627776 := root129_rup_cert (996764814212 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082P02LogUp = N3.frac (249191203553) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996764814212 : Int) * 274877906944 = (249191203553 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G015082P02LogArgument / pow2z q11EdgeS001G015082P02LogK)) = q11EdgeS001G015082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082P02LogY_exact : logCoordinate q11EdgeS001G015082P02LogDown = q11EdgeS001G015082P02LogY := by
  have hBridge1 : q11EdgeS001G015082P02LogDown = N3.frac (996764814211) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((996764814211 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-102746813565 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G015082P02LogDown - (1 : Rat)) = N3.frac (-102746813565) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((996764814211 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2096276441987 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G015082P02LogDown + (1 : Rat)) = N3.frac (2096276441987) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-102746813565 : Int) * 1099511627776 * (2096276441987 : Int) = (-102746813565 : Int) * 1099511627776 * (2096276441987 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G015082P02LogDown - (1 : Rat)) / (q11EdgeS001G015082P02LogDown + (1 : Rat))) = N3.frac (-102746813565) (2096276441987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G015082P02LogDown = ((q11EdgeS001G015082P02LogDown - (1 : Rat)) / (q11EdgeS001G015082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G015082P02LogDown = N3.frac (-102746813565) (2096276441987) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G015082P02LogY = N3.frac (-102746813565) (2096276441987) := rfl
  have hInt23 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-102746813565 : Int) * 2096276441987 = (-102746813565 : Int) * 2096276441987 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G015082P02LogDown = q11EdgeS001G015082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G015082P02LogH0 : Rat := ((1639961597832487940509373520808323081686296737329520042272097516293172657004669577299792905654049321861272982451826786226924 : Rat) / 1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849)
def q11EdgeS001G015082P02LogH1 : Rat := ((373435030598549143483476828625938218898137984712853404411728633037788821012288267618358141778452161 : Rat) / 1118689816519501302932435090555650290283634147095515150561700192134513058583567839307854745554856163)
def q11EdgeS001G015082P02LogH2 : Rat := ((85003599454113780557534865645155023864354692984525717831357102440131689184 : Rat) / 424288564574905372828645554955554154853637275076880269358252834470938954045)
def q11EdgeS001G015082P02LogH3 : Rat := ((2763811966711590947442083203706710335582131688323 : Rat) / 19310530948332322701050085556514709601621723732561)
def q11EdgeS001G015082P02LogH4 : Rat := ((4403012391164207795788444 : Rat) / 39549374291067085588573521)
def q11EdgeS001G015082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082P02LogP1 : Rat := ((10556907697760868009225 : Rat) / 4394374921229676176508169)
def q11EdgeS001G015082P02LogP2 : Rat := ((111448300139042670495555859137112014685100625 : Rat) / 19310530948332322701050085556514709601621723732561)
def q11EdgeS001G015082P02LogP3 : Rat := ((1176549417640223184624272141015306836931754764211292102812553265625 : Rat) / 84857712914981074565729110991110830970727455015376053871650566894187790809)
def q11EdgeS001G015082P02LogP4 : Rat := ((12420723603882138527712580330276921715170510717287405689128514017630999442180366375390625 : Rat) / 372896605506500434310811696851883430094544715698505050187233397378171019527855946435951581851618721)
def q11EdgeS001G015082P02LogP5 : Rat := ((131124432625583458545648957315547580485235700677135363051611394013753243402734021346860141301565218875478515625 : Rat) / 1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849)
def q11EdgeS001G015082P02LogP6 : Rat := ((1384268532149548318649027229252246946132689451042205173189555701877618521428608773378655232233365586210652954621983996977851806640625 : Rat) / 7200831441161345859088698754455770364662353788425409819945791735330182526586014230642497801198392962816960256050786683823138491480701019879944874481)
theorem q11EdgeS001G015082P02LogH6_exact : hsum (q11EdgeS001G015082P02LogY ^ 2) 6 0 = q11EdgeS001G015082P02LogH6 := by
  have hBridge1 : q11EdgeS001G015082P02LogY = N3.frac (-102746813565) (2096276441987) := rfl
  have hInt2 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102746813565 : Int) * (-102746813565 : Int) * (4394374921229676176508169 : Int) = (10556907697760868009225 : Int) * 2096276441987 * 2096276441987 := rfl
  have hBridge6 : (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) = N3.frac (10556907697760868009225) (4394374921229676176508169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P02LogY ^ 2) = (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) := pow_two q11EdgeS001G015082P02LogY
  have hBridge8 : (q11EdgeS001G015082P02LogY ^ 2) = N3.frac (10556907697760868009225) (4394374921229676176508169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G015082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G015082P02LogH5_exact : hsum (q11EdgeS001G015082P02LogY ^ 2) 5 1 = q11EdgeS001G015082P02LogH5 := by
  have hBridge1 : q11EdgeS001G015082P02LogY = N3.frac (-102746813565) (2096276441987) := rfl
  have hInt2 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102746813565 : Int) * (-102746813565 : Int) * (4394374921229676176508169 : Int) = (10556907697760868009225 : Int) * 2096276441987 * 2096276441987 := rfl
  have hBridge6 : (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) = N3.frac (10556907697760868009225) (4394374921229676176508169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P02LogY ^ 2) = (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) := pow_two q11EdgeS001G015082P02LogY
  have hBridge8 : (q11EdgeS001G015082P02LogY ^ 2) = N3.frac (10556907697760868009225) (4394374921229676176508169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10556907697760868009225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4394374921229676176508169 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G015082P02LogY ^ 2) * q11EdgeS001G015082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082P02LogY ^ 2) * q11EdgeS001G015082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082P02LogY ^ 2) * q11EdgeS001G015082P02LogH6)) = q11EdgeS001G015082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P02LogY ^ 2) 5 0 q11EdgeS001G015082P02LogH6 q11EdgeS001G015082P02LogH5 q11EdgeS001G015082P02LogH6_exact hBridge32
theorem q11EdgeS001G015082P02LogH4_exact : hsum (q11EdgeS001G015082P02LogY ^ 2) 4 2 = q11EdgeS001G015082P02LogH4 := by
  have hBridge1 : q11EdgeS001G015082P02LogY = N3.frac (-102746813565) (2096276441987) := rfl
  have hInt2 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102746813565 : Int) * (-102746813565 : Int) * (4394374921229676176508169 : Int) = (10556907697760868009225 : Int) * 2096276441987 * 2096276441987 := rfl
  have hBridge6 : (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) = N3.frac (10556907697760868009225) (4394374921229676176508169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P02LogY ^ 2) = (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) := pow_two q11EdgeS001G015082P02LogY
  have hBridge8 : (q11EdgeS001G015082P02LogY ^ 2) = N3.frac (10556907697760868009225) (4394374921229676176508169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P02LogH4 = N3.frac (4403012391164207795788444) (39549374291067085588573521) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10556907697760868009225 : Int) * (1 : Int) * (4394374921229676176508169 : Int) = (959718881614624364475 : Int) * 4394374921229676176508169 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G015082P02LogY ^ 2) * q11EdgeS001G015082P02LogH5) = N3.frac (959718881614624364475) (4394374921229676176508169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39549374291067085588573521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4394374921229676176508169 + (959718881614624364475 : Int) * 9) * (39549374291067085588573521 : Int) = (4403012391164207795788444 : Int) * 9 * 4394374921229676176508169 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082P02LogY ^ 2) * q11EdgeS001G015082P02LogH5)) = N3.frac (4403012391164207795788444) (39549374291067085588573521) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39549374291067085588573521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39549374291067085588573521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4403012391164207795788444 : Int) * 39549374291067085588573521 = (4403012391164207795788444 : Int) * 39549374291067085588573521 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082P02LogY ^ 2) * q11EdgeS001G015082P02LogH5)) = q11EdgeS001G015082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P02LogY ^ 2) 4 1 q11EdgeS001G015082P02LogH5 q11EdgeS001G015082P02LogH4 q11EdgeS001G015082P02LogH5_exact hBridge32
theorem q11EdgeS001G015082P02LogH3_exact : hsum (q11EdgeS001G015082P02LogY ^ 2) 3 3 = q11EdgeS001G015082P02LogH3 := by
  have hBridge1 : q11EdgeS001G015082P02LogY = N3.frac (-102746813565) (2096276441987) := rfl
  have hInt2 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102746813565 : Int) * (-102746813565 : Int) * (4394374921229676176508169 : Int) = (10556907697760868009225 : Int) * 2096276441987 * 2096276441987 := rfl
  have hBridge6 : (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) = N3.frac (10556907697760868009225) (4394374921229676176508169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P02LogY ^ 2) = (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) := pow_two q11EdgeS001G015082P02LogY
  have hBridge8 : (q11EdgeS001G015082P02LogY ^ 2) = N3.frac (10556907697760868009225) (4394374921229676176508169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P02LogH3 = N3.frac (2763811966711590947442083203706710335582131688323) (19310530948332322701050085556514709601621723732561) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P02LogH4 = N3.frac (4403012391164207795788444) (39549374291067085588573521) := rfl
  have hInt19 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39549374291067085588573521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19310530948332322701050085556514709601621723732561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10556907697760868009225 : Int) * (4403012391164207795788444 : Int) * (19310530948332322701050085556514709601621723732561 : Int) = (5164688378401990149213838490323249636171155100 : Int) * 4394374921229676176508169 * 39549374291067085588573521 := rfl
  have hBridge23 : ((q11EdgeS001G015082P02LogY ^ 2) * q11EdgeS001G015082P02LogH4) = N3.frac (5164688378401990149213838490323249636171155100) (19310530948332322701050085556514709601621723732561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19310530948332322701050085556514709601621723732561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19310530948332322701050085556514709601621723732561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19310530948332322701050085556514709601621723732561 + (5164688378401990149213838490323249636171155100 : Int) * 7) * (19310530948332322701050085556514709601621723732561 : Int) = (2763811966711590947442083203706710335582131688323 : Int) * 7 * 19310530948332322701050085556514709601621723732561 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082P02LogY ^ 2) * q11EdgeS001G015082P02LogH4)) = N3.frac (2763811966711590947442083203706710335582131688323) (19310530948332322701050085556514709601621723732561) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19310530948332322701050085556514709601621723732561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19310530948332322701050085556514709601621723732561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2763811966711590947442083203706710335582131688323 : Int) * 19310530948332322701050085556514709601621723732561 = (2763811966711590947442083203706710335582131688323 : Int) * 19310530948332322701050085556514709601621723732561 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082P02LogY ^ 2) * q11EdgeS001G015082P02LogH4)) = q11EdgeS001G015082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P02LogY ^ 2) 3 2 q11EdgeS001G015082P02LogH4 q11EdgeS001G015082P02LogH3 q11EdgeS001G015082P02LogH4_exact hBridge32
theorem q11EdgeS001G015082P02LogH2_exact : hsum (q11EdgeS001G015082P02LogY ^ 2) 2 4 = q11EdgeS001G015082P02LogH2 := by
  have hBridge1 : q11EdgeS001G015082P02LogY = N3.frac (-102746813565) (2096276441987) := rfl
  have hInt2 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102746813565 : Int) * (-102746813565 : Int) * (4394374921229676176508169 : Int) = (10556907697760868009225 : Int) * 2096276441987 * 2096276441987 := rfl
  have hBridge6 : (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) = N3.frac (10556907697760868009225) (4394374921229676176508169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P02LogY ^ 2) = (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) := pow_two q11EdgeS001G015082P02LogY
  have hBridge8 : (q11EdgeS001G015082P02LogY ^ 2) = N3.frac (10556907697760868009225) (4394374921229676176508169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P02LogH2 = N3.frac (85003599454113780557534865645155023864354692984525717831357102440131689184) (424288564574905372828645554955554154853637275076880269358252834470938954045) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P02LogH3 = N3.frac (2763811966711590947442083203706710335582131688323) (19310530948332322701050085556514709601621723732561) := rfl
  have hInt19 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19310530948332322701050085556514709601621723732561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84857712914981074565729110991110830970727455015376053871650566894187790809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10556907697760868009225 : Int) * (2763811966711590947442083203706710335582131688323 : Int) * (84857712914981074565729110991110830970727455015376053871650566894187790809 : Int) = (29177307826541198361150930808838578725447593829932791941307109188779675 : Int) * 4394374921229676176508169 * 19310530948332322701050085556514709601621723732561 := rfl
  have hBridge23 : ((q11EdgeS001G015082P02LogY ^ 2) * q11EdgeS001G015082P02LogH3) = N3.frac (29177307826541198361150930808838578725447593829932791941307109188779675) (84857712914981074565729110991110830970727455015376053871650566894187790809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84857712914981074565729110991110830970727455015376053871650566894187790809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (424288564574905372828645554955554154853637275076880269358252834470938954045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84857712914981074565729110991110830970727455015376053871650566894187790809 + (29177307826541198361150930808838578725447593829932791941307109188779675 : Int) * 5) * (424288564574905372828645554955554154853637275076880269358252834470938954045 : Int) = (85003599454113780557534865645155023864354692984525717831357102440131689184 : Int) * 5 * 84857712914981074565729110991110830970727455015376053871650566894187790809 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082P02LogY ^ 2) * q11EdgeS001G015082P02LogH3)) = N3.frac (85003599454113780557534865645155023864354692984525717831357102440131689184) (424288564574905372828645554955554154853637275076880269358252834470938954045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (424288564574905372828645554955554154853637275076880269358252834470938954045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (424288564574905372828645554955554154853637275076880269358252834470938954045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85003599454113780557534865645155023864354692984525717831357102440131689184 : Int) * 424288564574905372828645554955554154853637275076880269358252834470938954045 = (85003599454113780557534865645155023864354692984525717831357102440131689184 : Int) * 424288564574905372828645554955554154853637275076880269358252834470938954045 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082P02LogY ^ 2) * q11EdgeS001G015082P02LogH3)) = q11EdgeS001G015082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P02LogY ^ 2) 2 3 q11EdgeS001G015082P02LogH3 q11EdgeS001G015082P02LogH2 q11EdgeS001G015082P02LogH3_exact hBridge32
theorem q11EdgeS001G015082P02LogH1_exact : hsum (q11EdgeS001G015082P02LogY ^ 2) 1 5 = q11EdgeS001G015082P02LogH1 := by
  have hBridge1 : q11EdgeS001G015082P02LogY = N3.frac (-102746813565) (2096276441987) := rfl
  have hInt2 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102746813565 : Int) * (-102746813565 : Int) * (4394374921229676176508169 : Int) = (10556907697760868009225 : Int) * 2096276441987 * 2096276441987 := rfl
  have hBridge6 : (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) = N3.frac (10556907697760868009225) (4394374921229676176508169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P02LogY ^ 2) = (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) := pow_two q11EdgeS001G015082P02LogY
  have hBridge8 : (q11EdgeS001G015082P02LogY ^ 2) = N3.frac (10556907697760868009225) (4394374921229676176508169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P02LogH1 = N3.frac (373435030598549143483476828625938218898137984712853404411728633037788821012288267618358141778452161) (1118689816519501302932435090555650290283634147095515150561700192134513058583567839307854745554856163) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P02LogH2 = N3.frac (85003599454113780557534865645155023864354692984525717831357102440131689184) (424288564574905372828645554955554154853637275076880269358252834470938954045) := rfl
  have hInt19 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (424288564574905372828645554955554154853637275076880269358252834470938954045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (372896605506500434310811696851883430094544715698505050187233397378171019527855946435951581851618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10556907697760868009225 : Int) * (85003599454113780557534865645155023864354692984525717831357102440131689184 : Int) * (372896605506500434310811696851883430094544715698505050187233397378171019527855946435951581851618721 : Int) = (179475030682903057555043924684929601197756338116118074831745219872600494810773727468853308944480 : Int) * 4394374921229676176508169 * 424288564574905372828645554955554154853637275076880269358252834470938954045 := rfl
  have hBridge23 : ((q11EdgeS001G015082P02LogY ^ 2) * q11EdgeS001G015082P02LogH2) = N3.frac (179475030682903057555043924684929601197756338116118074831745219872600494810773727468853308944480) (372896605506500434310811696851883430094544715698505050187233397378171019527855946435951581851618721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (372896605506500434310811696851883430094544715698505050187233397378171019527855946435951581851618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1118689816519501302932435090555650290283634147095515150561700192134513058583567839307854745554856163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 372896605506500434310811696851883430094544715698505050187233397378171019527855946435951581851618721 + (179475030682903057555043924684929601197756338116118074831745219872600494810773727468853308944480 : Int) * 3) * (1118689816519501302932435090555650290283634147095515150561700192134513058583567839307854745554856163 : Int) = (373435030598549143483476828625938218898137984712853404411728633037788821012288267618358141778452161 : Int) * 3 * 372896605506500434310811696851883430094544715698505050187233397378171019527855946435951581851618721 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082P02LogY ^ 2) * q11EdgeS001G015082P02LogH2)) = N3.frac (373435030598549143483476828625938218898137984712853404411728633037788821012288267618358141778452161) (1118689816519501302932435090555650290283634147095515150561700192134513058583567839307854745554856163) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1118689816519501302932435090555650290283634147095515150561700192134513058583567839307854745554856163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1118689816519501302932435090555650290283634147095515150561700192134513058583567839307854745554856163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (373435030598549143483476828625938218898137984712853404411728633037788821012288267618358141778452161 : Int) * 1118689816519501302932435090555650290283634147095515150561700192134513058583567839307854745554856163 = (373435030598549143483476828625938218898137984712853404411728633037788821012288267618358141778452161 : Int) * 1118689816519501302932435090555650290283634147095515150561700192134513058583567839307854745554856163 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082P02LogY ^ 2) * q11EdgeS001G015082P02LogH2)) = q11EdgeS001G015082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P02LogY ^ 2) 1 4 q11EdgeS001G015082P02LogH2 q11EdgeS001G015082P02LogH1 q11EdgeS001G015082P02LogH2_exact hBridge32
theorem q11EdgeS001G015082P02LogH0_exact : hsum (q11EdgeS001G015082P02LogY ^ 2) 0 6 = q11EdgeS001G015082P02LogH0 := by
  have hBridge1 : q11EdgeS001G015082P02LogY = N3.frac (-102746813565) (2096276441987) := rfl
  have hInt2 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102746813565 : Int) * (-102746813565 : Int) * (4394374921229676176508169 : Int) = (10556907697760868009225 : Int) * 2096276441987 * 2096276441987 := rfl
  have hBridge6 : (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) = N3.frac (10556907697760868009225) (4394374921229676176508169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P02LogY ^ 2) = (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) := pow_two q11EdgeS001G015082P02LogY
  have hBridge8 : (q11EdgeS001G015082P02LogY ^ 2) = N3.frac (10556907697760868009225) (4394374921229676176508169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P02LogH0 = N3.frac (1639961597832487940509373520808323081686296737329520042272097516293172657004669577299792905654049321861272982451826786226924) (1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P02LogH1 = N3.frac (373435030598549143483476828625938218898137984712853404411728633037788821012288267618358141778452161) (1118689816519501302932435090555650290283634147095515150561700192134513058583567839307854745554856163) := rfl
  have hInt19 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1118689816519501302932435090555650290283634147095515150561700192134513058583567839307854745554856163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10556907697760868009225 : Int) * (373435030598549143483476828625938218898137984712853404411728633037788821012288267618358141778452161 : Int) * (1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849 : Int) = (1314106383046462912726622990472639671070085951531352987118218005425312364555191429480873516296054359535074804580656395075 : Int) * 4394374921229676176508169 * 1118689816519501302932435090555650290283634147095515150561700192134513058583567839307854745554856163 := rfl
  have hBridge23 : ((q11EdgeS001G015082P02LogY ^ 2) * q11EdgeS001G015082P02LogH1) = N3.frac (1314106383046462912726622990472639671070085951531352987118218005425312364555191429480873516296054359535074804580656395075) (1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849 + (1314106383046462912726622990472639671070085951531352987118218005425312364555191429480873516296054359535074804580656395075 : Int) * 1) * (1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849 : Int) = (1639961597832487940509373520808323081686296737329520042272097516293172657004669577299792905654049321861272982451826786226924 : Int) * 1 * 1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082P02LogY ^ 2) * q11EdgeS001G015082P02LogH1)) = N3.frac (1639961597832487940509373520808323081686296737329520042272097516293172657004669577299792905654049321861272982451826786226924) (1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1639961597832487940509373520808323081686296737329520042272097516293172657004669577299792905654049321861272982451826786226924 : Int) * 1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849 = (1639961597832487940509373520808323081686296737329520042272097516293172657004669577299792905654049321861272982451826786226924 : Int) * 1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082P02LogY ^ 2) * q11EdgeS001G015082P02LogH1)) = q11EdgeS001G015082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P02LogY ^ 2) 0 5 q11EdgeS001G015082P02LogH1 q11EdgeS001G015082P02LogH0 q11EdgeS001G015082P02LogH1_exact hBridge32
theorem q11EdgeS001G015082P02LogP0_exact : (q11EdgeS001G015082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G015082P02LogP0 := by
  have hBridge1 : q11EdgeS001G015082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G015082P02LogP1_exact : (q11EdgeS001G015082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G015082P02LogP1 := by
  have hBridge1 : q11EdgeS001G015082P02LogP1 = N3.frac (10556907697760868009225) (4394374921229676176508169) := rfl
  have hBridge2 : q11EdgeS001G015082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082P02LogY = N3.frac (-102746813565) (2096276441987) := rfl
  have hInt4 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102746813565 : Int) * (-102746813565 : Int) * (4394374921229676176508169 : Int) = (10556907697760868009225 : Int) * 2096276441987 * 2096276441987 := rfl
  have hBridge8 : (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) = N3.frac (10556907697760868009225) (4394374921229676176508169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P02LogY ^ 2) = (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) := pow_two q11EdgeS001G015082P02LogY
  have hBridge10 : (q11EdgeS001G015082P02LogY ^ 2) = N3.frac (10556907697760868009225) (4394374921229676176508169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10556907697760868009225 : Int) * (4394374921229676176508169 : Int) = (10556907697760868009225 : Int) * 1 * 4394374921229676176508169 := rfl
  have hBridge15 : (q11EdgeS001G015082P02LogP0 * (q11EdgeS001G015082P02LogY ^ 2)) = N3.frac (10556907697760868009225) (4394374921229676176508169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10556907697760868009225 : Int) * 4394374921229676176508169 = (10556907697760868009225 : Int) * 4394374921229676176508169 := rfl
  have hBridge19 : (q11EdgeS001G015082P02LogP0 * (q11EdgeS001G015082P02LogY ^ 2)) = q11EdgeS001G015082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P02LogY ^ 2) 0 q11EdgeS001G015082P02LogP0 q11EdgeS001G015082P02LogP1 q11EdgeS001G015082P02LogP0_exact hBridge19
theorem q11EdgeS001G015082P02LogP2_exact : (q11EdgeS001G015082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G015082P02LogP2 := by
  have hBridge1 : q11EdgeS001G015082P02LogP2 = N3.frac (111448300139042670495555859137112014685100625) (19310530948332322701050085556514709601621723732561) := rfl
  have hBridge2 : q11EdgeS001G015082P02LogP1 = N3.frac (10556907697760868009225) (4394374921229676176508169) := rfl
  have hBridge3 : q11EdgeS001G015082P02LogY = N3.frac (-102746813565) (2096276441987) := rfl
  have hInt4 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102746813565 : Int) * (-102746813565 : Int) * (4394374921229676176508169 : Int) = (10556907697760868009225 : Int) * 2096276441987 * 2096276441987 := rfl
  have hBridge8 : (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) = N3.frac (10556907697760868009225) (4394374921229676176508169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P02LogY ^ 2) = (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) := pow_two q11EdgeS001G015082P02LogY
  have hBridge10 : (q11EdgeS001G015082P02LogY ^ 2) = N3.frac (10556907697760868009225) (4394374921229676176508169) := hBridge9.trans hBridge8
  have hInt11 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19310530948332322701050085556514709601621723732561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10556907697760868009225 : Int) * (10556907697760868009225 : Int) * (19310530948332322701050085556514709601621723732561 : Int) = (111448300139042670495555859137112014685100625 : Int) * 4394374921229676176508169 * 4394374921229676176508169 := rfl
  have hBridge15 : (q11EdgeS001G015082P02LogP1 * (q11EdgeS001G015082P02LogY ^ 2)) = N3.frac (111448300139042670495555859137112014685100625) (19310530948332322701050085556514709601621723732561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19310530948332322701050085556514709601621723732561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19310530948332322701050085556514709601621723732561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (111448300139042670495555859137112014685100625 : Int) * 19310530948332322701050085556514709601621723732561 = (111448300139042670495555859137112014685100625 : Int) * 19310530948332322701050085556514709601621723732561 := rfl
  have hBridge19 : (q11EdgeS001G015082P02LogP1 * (q11EdgeS001G015082P02LogY ^ 2)) = q11EdgeS001G015082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P02LogY ^ 2) 1 q11EdgeS001G015082P02LogP1 q11EdgeS001G015082P02LogP2 q11EdgeS001G015082P02LogP1_exact hBridge19
theorem q11EdgeS001G015082P02LogP3_exact : (q11EdgeS001G015082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G015082P02LogP3 := by
  have hBridge1 : q11EdgeS001G015082P02LogP3 = N3.frac (1176549417640223184624272141015306836931754764211292102812553265625) (84857712914981074565729110991110830970727455015376053871650566894187790809) := rfl
  have hBridge2 : q11EdgeS001G015082P02LogP2 = N3.frac (111448300139042670495555859137112014685100625) (19310530948332322701050085556514709601621723732561) := rfl
  have hBridge3 : q11EdgeS001G015082P02LogY = N3.frac (-102746813565) (2096276441987) := rfl
  have hInt4 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102746813565 : Int) * (-102746813565 : Int) * (4394374921229676176508169 : Int) = (10556907697760868009225 : Int) * 2096276441987 * 2096276441987 := rfl
  have hBridge8 : (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) = N3.frac (10556907697760868009225) (4394374921229676176508169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P02LogY ^ 2) = (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) := pow_two q11EdgeS001G015082P02LogY
  have hBridge10 : (q11EdgeS001G015082P02LogY ^ 2) = N3.frac (10556907697760868009225) (4394374921229676176508169) := hBridge9.trans hBridge8
  have hInt11 : (19310530948332322701050085556514709601621723732561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84857712914981074565729110991110830970727455015376053871650566894187790809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (111448300139042670495555859137112014685100625 : Int) * (10556907697760868009225 : Int) * (84857712914981074565729110991110830970727455015376053871650566894187790809 : Int) = (1176549417640223184624272141015306836931754764211292102812553265625 : Int) * 19310530948332322701050085556514709601621723732561 * 4394374921229676176508169 := rfl
  have hBridge15 : (q11EdgeS001G015082P02LogP2 * (q11EdgeS001G015082P02LogY ^ 2)) = N3.frac (1176549417640223184624272141015306836931754764211292102812553265625) (84857712914981074565729110991110830970727455015376053871650566894187790809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84857712914981074565729110991110830970727455015376053871650566894187790809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84857712914981074565729110991110830970727455015376053871650566894187790809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1176549417640223184624272141015306836931754764211292102812553265625 : Int) * 84857712914981074565729110991110830970727455015376053871650566894187790809 = (1176549417640223184624272141015306836931754764211292102812553265625 : Int) * 84857712914981074565729110991110830970727455015376053871650566894187790809 := rfl
  have hBridge19 : (q11EdgeS001G015082P02LogP2 * (q11EdgeS001G015082P02LogY ^ 2)) = q11EdgeS001G015082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P02LogY ^ 2) 2 q11EdgeS001G015082P02LogP2 q11EdgeS001G015082P02LogP3 q11EdgeS001G015082P02LogP2_exact hBridge19
theorem q11EdgeS001G015082P02LogP4_exact : (q11EdgeS001G015082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G015082P02LogP4 := by
  have hBridge1 : q11EdgeS001G015082P02LogP4 = N3.frac (12420723603882138527712580330276921715170510717287405689128514017630999442180366375390625) (372896605506500434310811696851883430094544715698505050187233397378171019527855946435951581851618721) := rfl
  have hBridge2 : q11EdgeS001G015082P02LogP3 = N3.frac (1176549417640223184624272141015306836931754764211292102812553265625) (84857712914981074565729110991110830970727455015376053871650566894187790809) := rfl
  have hBridge3 : q11EdgeS001G015082P02LogY = N3.frac (-102746813565) (2096276441987) := rfl
  have hInt4 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102746813565 : Int) * (-102746813565 : Int) * (4394374921229676176508169 : Int) = (10556907697760868009225 : Int) * 2096276441987 * 2096276441987 := rfl
  have hBridge8 : (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) = N3.frac (10556907697760868009225) (4394374921229676176508169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P02LogY ^ 2) = (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) := pow_two q11EdgeS001G015082P02LogY
  have hBridge10 : (q11EdgeS001G015082P02LogY ^ 2) = N3.frac (10556907697760868009225) (4394374921229676176508169) := hBridge9.trans hBridge8
  have hInt11 : (84857712914981074565729110991110830970727455015376053871650566894187790809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (372896605506500434310811696851883430094544715698505050187233397378171019527855946435951581851618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1176549417640223184624272141015306836931754764211292102812553265625 : Int) * (10556907697760868009225 : Int) * (372896605506500434310811696851883430094544715698505050187233397378171019527855946435951581851618721 : Int) = (12420723603882138527712580330276921715170510717287405689128514017630999442180366375390625 : Int) * 84857712914981074565729110991110830970727455015376053871650566894187790809 * 4394374921229676176508169 := rfl
  have hBridge15 : (q11EdgeS001G015082P02LogP3 * (q11EdgeS001G015082P02LogY ^ 2)) = N3.frac (12420723603882138527712580330276921715170510717287405689128514017630999442180366375390625) (372896605506500434310811696851883430094544715698505050187233397378171019527855946435951581851618721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (372896605506500434310811696851883430094544715698505050187233397378171019527855946435951581851618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (372896605506500434310811696851883430094544715698505050187233397378171019527855946435951581851618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12420723603882138527712580330276921715170510717287405689128514017630999442180366375390625 : Int) * 372896605506500434310811696851883430094544715698505050187233397378171019527855946435951581851618721 = (12420723603882138527712580330276921715170510717287405689128514017630999442180366375390625 : Int) * 372896605506500434310811696851883430094544715698505050187233397378171019527855946435951581851618721 := rfl
  have hBridge19 : (q11EdgeS001G015082P02LogP3 * (q11EdgeS001G015082P02LogY ^ 2)) = q11EdgeS001G015082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P02LogY ^ 2) 3 q11EdgeS001G015082P02LogP3 q11EdgeS001G015082P02LogP4 q11EdgeS001G015082P02LogP3_exact hBridge19
theorem q11EdgeS001G015082P02LogP5_exact : (q11EdgeS001G015082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G015082P02LogP5 := by
  have hBridge1 : q11EdgeS001G015082P02LogP5 = N3.frac (131124432625583458545648957315547580485235700677135363051611394013753243402734021346860141301565218875478515625) (1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849) := rfl
  have hBridge2 : q11EdgeS001G015082P02LogP4 = N3.frac (12420723603882138527712580330276921715170510717287405689128514017630999442180366375390625) (372896605506500434310811696851883430094544715698505050187233397378171019527855946435951581851618721) := rfl
  have hBridge3 : q11EdgeS001G015082P02LogY = N3.frac (-102746813565) (2096276441987) := rfl
  have hInt4 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102746813565 : Int) * (-102746813565 : Int) * (4394374921229676176508169 : Int) = (10556907697760868009225 : Int) * 2096276441987 * 2096276441987 := rfl
  have hBridge8 : (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) = N3.frac (10556907697760868009225) (4394374921229676176508169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P02LogY ^ 2) = (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) := pow_two q11EdgeS001G015082P02LogY
  have hBridge10 : (q11EdgeS001G015082P02LogY ^ 2) = N3.frac (10556907697760868009225) (4394374921229676176508169) := hBridge9.trans hBridge8
  have hInt11 : (372896605506500434310811696851883430094544715698505050187233397378171019527855946435951581851618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12420723603882138527712580330276921715170510717287405689128514017630999442180366375390625 : Int) * (10556907697760868009225 : Int) * (1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849 : Int) = (131124432625583458545648957315547580485235700677135363051611394013753243402734021346860141301565218875478515625 : Int) * 372896605506500434310811696851883430094544715698505050187233397378171019527855946435951581851618721 * 4394374921229676176508169 := rfl
  have hBridge15 : (q11EdgeS001G015082P02LogP4 * (q11EdgeS001G015082P02LogY ^ 2)) = N3.frac (131124432625583458545648957315547580485235700677135363051611394013753243402734021346860141301565218875478515625) (1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (131124432625583458545648957315547580485235700677135363051611394013753243402734021346860141301565218875478515625 : Int) * 1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849 = (131124432625583458545648957315547580485235700677135363051611394013753243402734021346860141301565218875478515625 : Int) * 1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849 := rfl
  have hBridge19 : (q11EdgeS001G015082P02LogP4 * (q11EdgeS001G015082P02LogY ^ 2)) = q11EdgeS001G015082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P02LogY ^ 2) 4 q11EdgeS001G015082P02LogP4 q11EdgeS001G015082P02LogP5 q11EdgeS001G015082P02LogP4_exact hBridge19
theorem q11EdgeS001G015082P02LogP6_exact : (q11EdgeS001G015082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G015082P02LogP6 := by
  have hBridge1 : q11EdgeS001G015082P02LogP6 = N3.frac (1384268532149548318649027229252246946132689451042205173189555701877618521428608773378655232233365586210652954621983996977851806640625) (7200831441161345859088698754455770364662353788425409819945791735330182526586014230642497801198392962816960256050786683823138491480701019879944874481) := rfl
  have hBridge2 : q11EdgeS001G015082P02LogP5 = N3.frac (131124432625583458545648957315547580485235700677135363051611394013753243402734021346860141301565218875478515625) (1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849) := rfl
  have hBridge3 : q11EdgeS001G015082P02LogY = N3.frac (-102746813565) (2096276441987) := rfl
  have hInt4 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102746813565 : Int) * (-102746813565 : Int) * (4394374921229676176508169 : Int) = (10556907697760868009225 : Int) * 2096276441987 * 2096276441987 := rfl
  have hBridge8 : (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) = N3.frac (10556907697760868009225) (4394374921229676176508169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P02LogY ^ 2) = (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) := pow_two q11EdgeS001G015082P02LogY
  have hBridge10 : (q11EdgeS001G015082P02LogY ^ 2) = N3.frac (10556907697760868009225) (4394374921229676176508169) := hBridge9.trans hBridge8
  have hInt11 : (1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7200831441161345859088698754455770364662353788425409819945791735330182526586014230642497801198392962816960256050786683823138491480701019879944874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131124432625583458545648957315547580485235700677135363051611394013753243402734021346860141301565218875478515625 : Int) * (10556907697760868009225 : Int) * (7200831441161345859088698754455770364662353788425409819945791735330182526586014230642497801198392962816960256050786683823138491480701019879944874481 : Int) = (1384268532149548318649027229252246946132689451042205173189555701877618521428608773378655232233365586210652954621983996977851806640625 : Int) * 1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849 * 4394374921229676176508169 := rfl
  have hBridge15 : (q11EdgeS001G015082P02LogP5 * (q11EdgeS001G015082P02LogY ^ 2)) = N3.frac (1384268532149548318649027229252246946132689451042205173189555701877618521428608773378655232233365586210652954621983996977851806640625) (7200831441161345859088698754455770364662353788425409819945791735330182526586014230642497801198392962816960256050786683823138491480701019879944874481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7200831441161345859088698754455770364662353788425409819945791735330182526586014230642497801198392962816960256050786683823138491480701019879944874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7200831441161345859088698754455770364662353788425409819945791735330182526586014230642497801198392962816960256050786683823138491480701019879944874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1384268532149548318649027229252246946132689451042205173189555701877618521428608773378655232233365586210652954621983996977851806640625 : Int) * 7200831441161345859088698754455770364662353788425409819945791735330182526586014230642497801198392962816960256050786683823138491480701019879944874481 = (1384268532149548318649027229252246946132689451042205173189555701877618521428608773378655232233365586210652954621983996977851806640625 : Int) * 7200831441161345859088698754455770364662353788425409819945791735330182526586014230642497801198392962816960256050786683823138491480701019879944874481 := rfl
  have hBridge19 : (q11EdgeS001G015082P02LogP5 * (q11EdgeS001G015082P02LogY ^ 2)) = q11EdgeS001G015082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P02LogY ^ 2) 5 q11EdgeS001G015082P02LogP5 q11EdgeS001G015082P02LogP6 q11EdgeS001G015082P02LogP5_exact hBridge19
def q11EdgeS001G015082P02LogPositive : QI := ⟨((708188745807 : Rat) / 549755813888), ((44261796613 : Rat) / 34359738368)⟩
theorem q11EdgeS001G015082P02LogPositive_exact : logPos q11EdgeS001G015082P02LogArgument q11EdgeS001G015082P02LogK = q11EdgeS001G015082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G015082P02LogArgument q11EdgeS001G015082P02LogK q11EdgeS001G015082P02LogDown q11EdgeS001G015082P02LogUp q11EdgeS001G015082P02LogY q11EdgeS001G015082P02LogH0 q11EdgeS001G015082P02LogP6 q11EdgeS001G015082P02LogPositive
    q11EdgeS001G015082P02LogDown_exact q11EdgeS001G015082P02LogUp_exact q11EdgeS001G015082P02LogY_exact q11EdgeS001G015082P02LogH0_exact q11EdgeS001G015082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P02LogDown = N3.frac (996764814211) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G015082P02LogUp = N3.frac (249191203553) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G015082P02LogY = N3.frac (-102746813565) (2096276441987) := rfl
  have hBridge7 : q11EdgeS001G015082P02LogH0 = N3.frac (1639961597832487940509373520808323081686296737329520042272097516293172657004669577299792905654049321861272982451826786226924) (1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849) := rfl
  have hBridge8 : q11EdgeS001G015082P02LogP6 = N3.frac (1384268532149548318649027229252246946132689451042205173189555701877618521428608773378655232233365586210652954621983996977851806640625) (7200831441161345859088698754455770364662353788425409819945791735330182526586014230642497801198392962816960256050786683823138491480701019879944874481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (996764814211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 996764814210 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G015082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2096276441987 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2096276441986 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-102746813565 : Int) * 1 < (0 : Int) * 2096276441987 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102746813564 rfl
  have hBridge16 : q11EdgeS001G015082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G015082P02LogY) = N3.frac (102746813565) (2096276441987) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-102746813565) (2096276441987))
  have hInt18 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3435058133046558186154678930879184679004174578828026580222646074497590964939386039804911293143205017054626577381771115342764280313443963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-102746813565 : Int) * (1639961597832487940509373520808323081686296737329520042272097516293172657004669577299792905654049321861272982451826786226924 : Int) * (3435058133046558186154678930879184679004174578828026580222646074497590964939386039804911293143205017054626577381771115342764280313443963 : Int) = (-168500828546254146523627412277440419774308196685663971754262122508074160871614476393249177790346240060594893921549363398130870011424060 : Int) * 2096276441987 * 1638647491449441477596646897817850442015226651377988689284979298287747344640114385870312032137753267501737907647246129831849 := rfl
  have hBridge22 : (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogH0) = N3.frac (-168500828546254146523627412277440419774308196685663971754262122508074160871614476393249177790346240060594893921549363398130870011424060) (3435058133046558186154678930879184679004174578828026580222646074497590964939386039804911293143205017054626577381771115342764280313443963) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3435058133046558186154678930879184679004174578828026580222646074497590964939386039804911293143205017054626577381771115342764280313443963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3435058133046558186154678930879184679004174578828026580222646074497590964939386039804911293143205017054626577381771115342764280313443963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-168500828546254146523627412277440419774308196685663971754262122508074160871614476393249177790346240060594893921549363398130870011424060 : Int) * (3435058133046558186154678930879184679004174578828026580222646074497590964939386039804911293143205017054626577381771115342764280313443963 : Int) = (-337001657092508293047254824554880839548616393371327943508524245016148321743228952786498355580692480121189787843098726796261740022848120 : Int) * 1 * 3435058133046558186154678930879184679004174578828026580222646074497590964939386039804911293143205017054626577381771115342764280313443963 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogH0)) = N3.frac (-337001657092508293047254824554880839548616393371327943508524245016148321743228952786498355580692480121189787843098726796261740022848120) (3435058133046558186154678930879184679004174578828026580222646074497590964939386039804911293143205017054626577381771115342764280313443963) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7200831441161345859088698754455770364662353788425409819945791735330182526586014230642497801198392962816960256050786683823138491480701019879944874481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15094933312825827636686793291232220862595516516205028280498294604151665429483007945527004479690638064796196634292931597537087487304710445230452995374727993233747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102746813565 : Int) * (1384268532149548318649027229252246946132689451042205173189555701877618521428608773378655232233365586210652954621983996977851806640625 : Int) * (15094933312825827636686793291232220862595516516205028280498294604151665429483007945527004479690638064796196634292931597537087487304710445230452995374727993233747 : Int) = (142229180796665849795190813392589131331636040778275649876185816106002390667416223095660024296693392458872893945461394787896863011102725830078125 : Int) * 2096276441987 * 7200831441161345859088698754455770364662353788425409819945791735330182526586014230642497801198392962816960256050786683823138491480701019879944874481 := rfl
  have hBridge32 : ((-q11EdgeS001G015082P02LogY) * q11EdgeS001G015082P02LogP6) = N3.frac (142229180796665849795190813392589131331636040778275649876185816106002390667416223095660024296693392458872893945461394787896863011102725830078125) (15094933312825827636686793291232220862595516516205028280498294604151665429483007945527004479690638064796196634292931597537087487304710445230452995374727993233747) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2096276441987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-102746813565 : Int) * (-102746813565 : Int) * (4394374921229676176508169 : Int) = (10556907697760868009225 : Int) * 2096276441987 * 2096276441987 := rfl
  have hBridge37 : (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) = N3.frac (10556907697760868009225) (4394374921229676176508169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G015082P02LogY ^ 2) = (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogY) := pow_two q11EdgeS001G015082P02LogY
  have hBridge39 : (q11EdgeS001G015082P02LogY ^ 2) = N3.frac (10556907697760868009225) (4394374921229676176508169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4394374921229676176508169 - (10556907697760868009225 : Int) * 1) * (4394374921229676176508169 : Int) = (4383818013531915308498944 : Int) * 1 * 4394374921229676176508169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G015082P02LogY ^ 2)) = N3.frac (4383818013531915308498944) (4394374921229676176508169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15094933312825827636686793291232220862595516516205028280498294604151665429483007945527004479690638064796196634292931597537087487304710445230452995374727993233747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4394374921229676176508169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15058669721178812350668755322482921029364595774672961926486964330416365586541316940825381885852752220965412039914546826045024940679277326173409582196596588675072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4383818013531915308498944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (142229180796665849795190813392589131331636040778275649876185816106002390667416223095660024296693392458872893945461394787896863011102725830078125 : Int) * 4394374921229676176508169 * (15058669721178812350668755322482921029364595774672961926486964330416365586541316940825381885852752220965412039914546826045024940679277326173409582196596588675072 : Int) = (142229180796665849795190813392589131331636040778275649876185816106002390667416223095660024296693392458872893945461394787896863011102725830078125 : Int) * 15094933312825827636686793291232220862595516516205028280498294604151665429483007945527004479690638064796196634292931597537087487304710445230452995374727993233747 * (4383818013531915308498944 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G015082P02LogY) * q11EdgeS001G015082P02LogP6) / ((1 : Rat) - (q11EdgeS001G015082P02LogY ^ 2))) = N3.frac (142229180796665849795190813392589131331636040778275649876185816106002390667416223095660024296693392458872893945461394787896863011102725830078125) (15058669721178812350668755322482921029364595774672961926486964330416365586541316940825381885852752220965412039914546826045024940679277326173409582196596588675072) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15058669721178812350668755322482921029364595774672961926486964330416365586541316940825381885852752220965412039914546826045024940679277326173409582196596588675072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (142229180796665849795190813392589131331636040778275649876185816106002390667416223095660024296693392458872893945461394787896863011102725830078125 : Int) * (7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536 : Int) = (142229180796665849795190813392589131331636040778275649876185816106002390667416223095660024296693392458872893945461394787896863011102725830078125 : Int) * 1 * 15058669721178812350668755322482921029364595774672961926486964330416365586541316940825381885852752220965412039914546826045024940679277326173409582196596588675072 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G015082P02LogY) * q11EdgeS001G015082P02LogP6) / ((1 : Rat) - (q11EdgeS001G015082P02LogY ^ 2)))) = N3.frac (142229180796665849795190813392589131331636040778275649876185816106002390667416223095660024296693392458872893945461394787896863011102725830078125) (7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G015082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G015082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G015082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G015082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((249191203553 : Int) * 1099511627776 - (996764814211 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G015082P02LogUp - q11EdgeS001G015082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (996764814211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (996764814211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (996764814211 : Int) = (1 : Int) * 1099511627776 * (996764814211 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G015082P02LogUp - q11EdgeS001G015082P02LogDown) / q11EdgeS001G015082P02LogDown) = N3.frac (1) (996764814211) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3435058133046558186154678930879184679004174578828026580222646074497590964939386039804911293143205017054626577381771115342764280313443963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-337001657092508293047254824554880839548616393371327943508524245016148321743228952786498355580692480121189787843098726796261740022848120 : Int) * 7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536 - (142229180796665849795190813392589131331636040778275649876185816106002390667416223095660024296693392458872893945461394787896863011102725830078125 : Int) * 3435058133046558186154678930879184679004174578828026580222646074497590964939386039804911293143205017054626577381771115342764280313443963) * (7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536 : Int) = (-738676967476121843633908420700845094093589517760547617608350240057461682484233988226214601400883159179134501634404553070604660170751331824207392303216276270765 : Int) * 3435058133046558186154678930879184679004174578828026580222646074497590964939386039804911293143205017054626577381771115342764280313443963 * 7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082P02LogY) * q11EdgeS001G015082P02LogP6) / ((1 : Rat) - (q11EdgeS001G015082P02LogY ^ 2))))) = N3.frac (-738676967476121843633908420700845094093589517760547617608350240057461682484233988226214601400883159179134501634404553070604660170751331824207392303216276270765) (7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G015082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3590266638083174789111317473049860246029995864551773530599347193340388676295594439703317138159931235543587694147717195998436198396510440390922923611783168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-738676967476121843633908420700845094093589517760547617608350240057461682484233988226214601400883159179134501634404553070604660170751331824207392303216276270765 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536) * (3590266638083174789111317473049860246029995864551773530599347193340388676295594439703317138159931235543587694147717195998436198396510440390922923611783168000000000000000000000 : Int) = (4624937769290156216342539617952337036845751794709904712647361216660420417541484763903424325221140993815795921630822477114345077152192018524633246968009527143443615182375845487 : Int) * 7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082P02LogY) * q11EdgeS001G015082P02LogP6) / ((1 : Rat) - (q11EdgeS001G015082P02LogY ^ 2))))) + ((q11EdgeS001G015082P02LogK : Rat) * L2.lo)) = N3.frac (4624937769290156216342539617952337036845751794709904712647361216660420417541484763903424325221140993815795921630822477114345077152192018524633246968009527143443615182375845487) (3590266638083174789111317473049860246029995864551773530599347193340388676295594439703317138159931235543587694147717195998436198396510440390922923611783168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3435058133046558186154678930879184679004174578828026580222646074497590964939386039804911293143205017054626577381771115342764280313443963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-337001657092508293047254824554880839548616393371327943508524245016148321743228952786498355580692480121189787843098726796261740022848120 : Int) * 7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536 + (142229180796665849795190813392589131331636040778275649876185816106002390667416223095660024296693392458872893945461394787896863011102725830078125 : Int) * 3435058133046558186154678930879184679004174578828026580222646074497590964939386039804911293143205017054626577381771115342764280313443963) * (7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536 : Int) = (-738676967476121559175546827369145503711962732582284954336268683506161930112601776221433266568436967859085908247619635324816769247961756030481370097764616114515 : Int) * 3435058133046558186154678930879184679004174578828026580222646074497590964939386039804911293143205017054626577381771115342764280313443963 * 7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P02LogY) * q11EdgeS001G015082P02LogP6) / ((1 : Rat) - (q11EdgeS001G015082P02LogY ^ 2))))) = N3.frac (-738676967476121559175546827369145503711962732582284954336268683506161930112601776221433266568436967859085908247619635324816769247961756030481370097764616114515) (7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (996764814211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-738676967476121559175546827369145503711962732582284954336268683506161930112601776221433266568436967859085908247619635324816769247961756030481370097764616114515 : Int) * 996764814211 + (1 : Int) * 7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536) * (7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536 : Int) = (-738676967468567786456804409830639045597143485107869754252535718042981137644864210614930996788837071168279567336068790706399043681520992426419562251255235481939 : Int) * 7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536 * 996764814211 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P02LogY) * q11EdgeS001G015082P02LogP6) / ((1 : Rat) - (q11EdgeS001G015082P02LogY ^ 2))))) + ((q11EdgeS001G015082P02LogUp - q11EdgeS001G015082P02LogDown) / q11EdgeS001G015082P02LogDown)) = N3.frac (-738676967468567786456804409830639045597143485107869754252535718042981137644864210614930996788837071168279567336068790706399043681520992426419562251255235481939) (7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G015082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3590266638083174789111317473049860246029995864551773530599347193340388676295594439703317138159931235543587694147717195998436198396510440390922923611783168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-738676967468567786456804409830639045597143485107869754252535718042981137644864210614930996788837071168279567336068790706399043681520992426419562251255235481939 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536) * (3590266638083174789111317473049860246029995864551773530599347193340388676295594439703317138159931235543587694147717195998436198396510440390922923611783168000000000000000000000 : Int) = (4624937769293758271506954348306352797671440532567323146974095338836187127234371470227858591406227914054138357555442397170292871365079251411821612423942296019995915436337693073 : Int) * 7529334860589406175334377661241460514682297887336480963243482165208182793270658470412690942926376110482706019957273413022512470339638663086704791098298294337536 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P02LogY) * q11EdgeS001G015082P02LogP6) / ((1 : Rat) - (q11EdgeS001G015082P02LogY ^ 2))))) + ((q11EdgeS001G015082P02LogUp - q11EdgeS001G015082P02LogDown) / q11EdgeS001G015082P02LogDown)) + ((q11EdgeS001G015082P02LogK : Rat) * L2.hi)) = N3.frac (4624937769293758271506954348306352797671440532567323146974095338836187127234371470227858591406227914054138357555442397170292871365079251411821612423942296019995915436337693073) (3590266638083174789111317473049860246029995864551773530599347193340388676295594439703317138159931235543587694147717195998436198396510440390922923611783168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3590266638083174789111317473049860246029995864551773530599347193340388676295594439703317138159931235543587694147717195998436198396510440390922923611783168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1416377491614 : Int) * 3590266638083174789111317473049860246029995864551773530599347193340388676295594439703317138159931235543587694147717195998436198396510440390922923611783168000000000000000000000 ≤ (4624937769290156216342539617952337036845751794709904712647361216660420417541484763903424325221140993815795921630822477114345077152192018524633246968009527143443615182375845487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1246132585099665831373145740422599995326422607449613871999864916179622661327028982230662316453585294145840693163402108311446242876767207535595162657391623248212978435633446912 rfl
  have hInt115 : (4624937769290156216342539617952337036845751794709904712647361216660420417541484763903424325221140993815795921630822477114345077152192018524633246968009527143443615182375845487 : Int) * 1099511627776 < ((1416377491614 : Int)+1) * 3590266638083174789111317473049860246029995864551773530599347193340388676295594439703317138159931235543587694147717195998436198396510440390922923611783168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2344134052983508957738171732627260250703573257102159658599482277160766014968565457472654821706345941397747000984315087686989955519743232855327760954391544751787021564366553087 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082P02LogY) * q11EdgeS001G015082P02LogP6) / ((1 : Rat) - (q11EdgeS001G015082P02LogY ^ 2))))) + ((q11EdgeS001G015082P02LogK : Rat) * L2.lo))) = N3.frac (1416377491614) 1099511627776 := root129_rdn_cert (1416377491614 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3590266638083174789111317473049860246029995864551773530599347193340388676295594439703317138159931235543587694147717195998436198396510440390922923611783168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1416377491616 : Int)-1) * 3590266638083174789111317473049860246029995864551773530599347193340388676295594439703317138159931235543587694147717195998436198396510440390922923611783168000000000000000000000 < (4624937769293758271506954348306352797671440532567323146974095338836187127234371470227858591406227914054138357555442397170292871365079251411821612423942296019995915436337693073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1616367484181078524157814191184857707217524066634629648840231478096733504161428518004338545600223670178080933845833117801324153001136645526079342922418906278902210718909595647 rfl
  have hInt119 : (4624937769293758271506954348306352797671440532567323146974095338836187127234371470227858591406227914054138357555442397170292871365079251411821612423942296019995915436337693073 : Int) * 1099511627776 ≤ (1416377491616 : Int) * 3590266638083174789111317473049860246029995864551773530599347193340388676295594439703317138159931235543587694147717195998436198396510440390922923611783168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1973899153902096264953503281865002538812471797917143881759115715243655172134165921698978592559707565365506760301884078197112045395373794864843580689364261721097789281090404352 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P02LogY) * q11EdgeS001G015082P02LogP6) / ((1 : Rat) - (q11EdgeS001G015082P02LogY ^ 2))))) + ((q11EdgeS001G015082P02LogUp - q11EdgeS001G015082P02LogDown) / q11EdgeS001G015082P02LogDown)) + ((q11EdgeS001G015082P02LogK : Rat) * L2.hi))) = N3.frac (1416377491616) 1099511627776 := root129_rup_cert (1416377491616 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G015082P02LogPositive.lo = N3.frac (708188745807) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G015082P02LogPositive.hi = N3.frac (44261796613) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1416377491614 : Int) * 549755813888 = (708188745807 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082P02LogY) * q11EdgeS001G015082P02LogP6) / ((1 : Rat) - (q11EdgeS001G015082P02LogY ^ 2))))) + ((q11EdgeS001G015082P02LogK : Rat) * L2.lo))) = q11EdgeS001G015082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1416377491616 : Int) * 34359738368 = (44261796613 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G015082P02LogY * q11EdgeS001G015082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P02LogY) * q11EdgeS001G015082P02LogP6) / ((1 : Rat) - (q11EdgeS001G015082P02LogY ^ 2))))) + ((q11EdgeS001G015082P02LogUp - q11EdgeS001G015082P02LogDown) / q11EdgeS001G015082P02LogDown)) + ((q11EdgeS001G015082P02LogK : Rat) * L2.hi))) = q11EdgeS001G015082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G015082P02LogValue : QI := ⟨((708188745807 : Rat) / 549755813888), ((44261796613 : Rat) / 34359738368)⟩
theorem q11EdgeS001G015082P02LogValue_exact : logI q11EdgeS001G015082P02LogArgument = q11EdgeS001G015082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G015082P02LogArgument q11EdgeS001G015082P02LogK q11EdgeS001G015082P02LogPositive q11EdgeS001G015082P02LogValue q11EdgeS001G015082P02LogK_exact q11EdgeS001G015082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P02LogArgument = N3.frac (90984467744408725622289919537488472910829481) (25090793436335922336315924129178512025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25090793436335922336315924129178512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25090793436335922336315924129178512024999999 rfl
  have hInt7 : (0 : Int) * 25090793436335922336315924129178512025000000 < (90984467744408725622289919537488472910829481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90984467744408725622289919537488472910829480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G015082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082P02LogPositive.lo = N3.frac (708188745807) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G015082P02LogPositive.hi = N3.frac (44261796613) (34359738368) := rfl
  have hBridge11 : q11EdgeS001G015082P02LogValue.lo = N3.frac (708188745807) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G015082P02LogValue.hi = N3.frac (44261796613) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (708188745807 : Int) * 549755813888 = (708188745807 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G015082P02LogPositive.lo = q11EdgeS001G015082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (44261796613 : Int) * 34359738368 = (44261796613 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS001G015082P02LogPositive.hi = q11EdgeS001G015082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G015082P02AtanMagnitude : Rat := ((9526101960948560492941 : Rat) / 487697830650000000000)
def q11EdgeS001G015082P02AtanReduced : Rat := ((487697830650000000000 : Rat) / 9526101960948560492941)
def q11EdgeS001G015082P02AtanRatio : Rat := ((487697830650000000000 : Rat) / 9526101960948560492941)
def q11EdgeS001G015082P02AtanDown : Rat := ((14072635319 : Rat) / 274877906944)
def q11EdgeS001G015082P02AtanUp : Rat := ((56290541277 : Rat) / 1099511627776)
def q11EdgeS001G015082P02AtanIndex : Nat := 0
theorem q11EdgeS001G015082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G015082P02AtanArgument = q11EdgeS001G015082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G015082P02AtanArgument = N3.frac (9526101960948560492941) (487697830650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt5 : (0 : Int) * 487697830650000000000 ≤ (9526101960948560492941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9526101960948560492941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G015082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G015082P02AtanMagnitude = N3.frac (9526101960948560492941) (487697830650000000000) := rfl
  have hInt8 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9526101960948560492941 : Int) * 487697830650000000000 = (9526101960948560492941 : Int) * 487697830650000000000 := rfl
  have hBridge11 : q11EdgeS001G015082P02AtanArgument = q11EdgeS001G015082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G015082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G015082P02AtanMagnitude = q11EdgeS001G015082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G015082P02AtanMagnitude = N3.frac (9526101960948560492941) (487697830650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt5 : (1 : Int) * 487697830650000000000 < (9526101960948560492941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9038404130298560492940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G015082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9526101960948560492941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9526101960948560492941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 487697830650000000000 * (9526101960948560492941 : Int) = (487697830650000000000 : Int) * 1 * (9526101960948560492941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G015082P02AtanMagnitude) = N3.frac (487697830650000000000) (9526101960948560492941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G015082P02AtanReduced = N3.frac (487697830650000000000) (9526101960948560492941) := rfl
  have hInt14 : (9526101960948560492941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9526101960948560492941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (487697830650000000000 : Int) * 9526101960948560492941 = (487697830650000000000 : Int) * 9526101960948560492941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G015082P02AtanMagnitude) = q11EdgeS001G015082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G015082P02AtanIndex_exact : atIdx q11EdgeS001G015082P02AtanReduced = q11EdgeS001G015082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G015082P02AtanReduced = N3.frac (487697830650000000000) (9526101960948560492941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9526101960948560492941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9526101960948560492940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (487697830650000000000 : Int) * 8 < (1 : Int) * 9526101960948560492941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5624519315748560492940 rfl
  have hBridge13 : q11EdgeS001G015082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G015082P02AtanIndex]
theorem q11EdgeS001G015082P02AtanRatio_exact : (q11EdgeS001G015082P02AtanReduced - (q11EdgeS001G015082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G015082P02AtanReduced * ((q11EdgeS001G015082P02AtanIndex : Rat) / 4)) = q11EdgeS001G015082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G015082P02AtanReduced = N3.frac (487697830650000000000) (9526101960948560492941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G015082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G015082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G015082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G015082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9526101960948560492941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9526101960948560492941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((487697830650000000000 : Int) * 1 - (0 : Int) * 9526101960948560492941) * (9526101960948560492941 : Int) = (487697830650000000000 : Int) * 9526101960948560492941 * 1 := rfl
  have hBridge16 : (q11EdgeS001G015082P02AtanReduced - ((q11EdgeS001G015082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (487697830650000000000) (9526101960948560492941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9526101960948560492941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (487697830650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9526101960948560492941 * 1 := rfl
  have hBridge22 : (q11EdgeS001G015082P02AtanReduced * ((q11EdgeS001G015082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G015082P02AtanReduced * ((q11EdgeS001G015082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9526101960948560492941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9526101960948560492941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (487697830650000000000 : Int) * 1 * (9526101960948560492941 : Int) = (487697830650000000000 : Int) * 9526101960948560492941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082P02AtanReduced - ((q11EdgeS001G015082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082P02AtanReduced * ((q11EdgeS001G015082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (487697830650000000000) (9526101960948560492941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G015082P02AtanRatio = N3.frac (487697830650000000000) (9526101960948560492941) := rfl
  have hInt35 : (9526101960948560492941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9526101960948560492941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (487697830650000000000 : Int) * 9526101960948560492941 = (487697830650000000000 : Int) * 9526101960948560492941 := rfl
  have hBridge38 : ((q11EdgeS001G015082P02AtanReduced - ((q11EdgeS001G015082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082P02AtanReduced * ((q11EdgeS001G015082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G015082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G015082P02AtanDown_exact : rdn q11EdgeS001G015082P02AtanRatio = q11EdgeS001G015082P02AtanDown := by
  have hBridge1 : q11EdgeS001G015082P02AtanRatio = N3.frac (487697830650000000000) (9526101960948560492941) := rfl
  have hInt2 : 0 < (9526101960948560492941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (56290541276 : Int) * 9526101960948560492941 ≤ (487697830650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8645999593721732867284 rfl
  have hInt4 : (487697830650000000000 : Int) * 1099511627776 < ((56290541276 : Int)+1) * 9526101960948560492941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 880102367226827625656 rfl
  have hBridge5 : (rdn q11EdgeS001G015082P02AtanRatio) = N3.frac (56290541276) 1099511627776 := root129_rdn_cert (56290541276 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082P02AtanDown = N3.frac (14072635319) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56290541276 : Int) * 274877906944 = (14072635319 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G015082P02AtanRatio) = q11EdgeS001G015082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G015082P02AtanUp_exact : rup q11EdgeS001G015082P02AtanRatio = q11EdgeS001G015082P02AtanUp := by
  have hBridge1 : q11EdgeS001G015082P02AtanRatio = N3.frac (487697830650000000000) (9526101960948560492941) := rfl
  have hInt2 : 0 < (9526101960948560492941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((56290541277 : Int)-1) * 9526101960948560492941 < (487697830650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8645999593721732867283 rfl
  have hInt4 : (487697830650000000000 : Int) * 1099511627776 ≤ (56290541277 : Int) * 9526101960948560492941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 880102367226827625657 rfl
  have hBridge5 : (rup q11EdgeS001G015082P02AtanRatio) = N3.frac (56290541277) 1099511627776 := root129_rup_cert (56290541277 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082P02AtanUp = N3.frac (56290541277) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56290541277 : Int) * 1099511627776 = (56290541277 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G015082P02AtanRatio) = q11EdgeS001G015082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G015082P02AtanH0 : Rat := ((8525553602261216726986043247893443400942839326072583773068774828555742732903237227828143344188483455059050338705560853 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G015082P02AtanH1 : Rat := ((37585335257814767120388137885114020947629299852774999746607331876772921641827089083294620771067 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G015082P02AtanH2 : Rat := ((298373378503759549265523409207748861435195531324822047117852172647801333 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G015082P02AtanH3 : Rat := ((564040374670486376212102937727958032502257669535 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G015082P02AtanH4 : Rat := ((829354149401663461524647 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G015082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082P02AtanP1 : Rat := ((198039064821566231761 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G015082P02AtanP2 : Rat := ((39219471195400511778882096577969165161121 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G015082P02AtanP3 : Rat := ((7766987398333471619475065950005675432039212182217222392564081 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G015082P02AtanP4 : Rat := ((1538166920846850448375409601766762790691963573127767367838560256275164693889976641 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G015082P02AtanP5 : Rat := ((304617138543978351123813716007400980197081332308663480416949173250481275563343004454361193674682294801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G015082P02AtanP6 : Rat := ((60326093245870950136218180538821281402439551870134568068021022146487298745352762657353886146746565949500747712521691374561 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G015082P02AtanH6_exact : hsum (-q11EdgeS001G015082P02AtanDown ^ 2) 6 0 = q11EdgeS001G015082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G015082P02AtanDown = N3.frac (14072635319) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14072635319 : Int) * (14072635319 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (198039064821566231761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanDown) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P02AtanDown ^ 2) = (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanDown) := pow_two q11EdgeS001G015082P02AtanDown
  have hBridge8 : (q11EdgeS001G015082P02AtanDown ^ 2) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P02AtanDown ^ 2)) = N3.frac (-198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G015082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G015082P02AtanH5_exact : hsum (-q11EdgeS001G015082P02AtanDown ^ 2) 5 1 = q11EdgeS001G015082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G015082P02AtanDown = N3.frac (14072635319) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14072635319 : Int) * (14072635319 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (198039064821566231761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanDown) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P02AtanDown ^ 2) = (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanDown) := pow_two q11EdgeS001G015082P02AtanDown
  have hBridge8 : (q11EdgeS001G015082P02AtanDown ^ 2) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P02AtanDown ^ 2)) = N3.frac (-198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-198039064821566231761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P02AtanDown ^ 2)) * q11EdgeS001G015082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082P02AtanDown ^ 2)) * q11EdgeS001G015082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082P02AtanDown ^ 2)) * q11EdgeS001G015082P02AtanH6)) = q11EdgeS001G015082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P02AtanDown ^ 2) 5 0 q11EdgeS001G015082P02AtanH6 q11EdgeS001G015082P02AtanH5 q11EdgeS001G015082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fc94584921679f8e : q11EdgeS001G015082P02AtanH4 = N3.frac (829354149401663461524647) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G015082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P02AtanH4_exact : hsum (-q11EdgeS001G015082P02AtanDown ^ 2) 4 2 = q11EdgeS001G015082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G015082P02AtanDown = N3.frac (14072635319) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14072635319 : Int) * (14072635319 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (198039064821566231761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanDown) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P02AtanDown ^ 2) = (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanDown) := pow_two q11EdgeS001G015082P02AtanDown
  have hBridge8 : (q11EdgeS001G015082P02AtanDown ^ 2) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P02AtanDown ^ 2)) = N3.frac (-198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P02AtanH4 = N3.frac (829354149401663461524647) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fc94584921679f8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-198039064821566231761 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-198039064821566231761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P02AtanDown ^ 2)) * q11EdgeS001G015082P02AtanH5) = N3.frac (-198039064821566231761) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-198039064821566231761 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829354149401663461524647 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082P02AtanDown ^ 2)) * q11EdgeS001G015082P02AtanH5)) = N3.frac (829354149401663461524647) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829354149401663461524647 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829354149401663461524647 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082P02AtanDown ^ 2)) * q11EdgeS001G015082P02AtanH5)) = q11EdgeS001G015082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P02AtanDown ^ 2) 4 1 q11EdgeS001G015082P02AtanH5 q11EdgeS001G015082P02AtanH4 q11EdgeS001G015082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_96a1c492286ab375 : q11EdgeS001G015082P02AtanH3 = N3.frac (564040374670486376212102937727958032502257669535) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G015082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P02AtanH3_exact : hsum (-q11EdgeS001G015082P02AtanDown ^ 2) 3 3 = q11EdgeS001G015082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G015082P02AtanDown = N3.frac (14072635319) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14072635319 : Int) * (14072635319 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (198039064821566231761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanDown) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P02AtanDown ^ 2) = (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanDown) := pow_two q11EdgeS001G015082P02AtanDown
  have hBridge8 : (q11EdgeS001G015082P02AtanDown ^ 2) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P02AtanDown ^ 2)) = N3.frac (-198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P02AtanH3 = N3.frac (564040374670486376212102937727958032502257669535) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_96a1c492286ab375
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P02AtanH4 = N3.frac (829354149401663461524647) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fc94584921679f8e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-198039064821566231761 : Int) * (829354149401663461524647 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-164244520153390955282615167720291643615713367 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P02AtanDown ^ 2)) * q11EdgeS001G015082P02AtanH4) = N3.frac (-164244520153390955282615167720291643615713367) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-164244520153390955282615167720291643615713367 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564040374670486376212102937727958032502257669535 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082P02AtanDown ^ 2)) * q11EdgeS001G015082P02AtanH4)) = N3.frac (564040374670486376212102937727958032502257669535) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564040374670486376212102937727958032502257669535 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564040374670486376212102937727958032502257669535 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082P02AtanDown ^ 2)) * q11EdgeS001G015082P02AtanH4)) = q11EdgeS001G015082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P02AtanDown ^ 2) 3 2 q11EdgeS001G015082P02AtanH4 q11EdgeS001G015082P02AtanH3 q11EdgeS001G015082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_15b4b328f6558b81 : q11EdgeS001G015082P02AtanH2 = N3.frac (298373378503759549265523409207748861435195531324822047117852172647801333) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G015082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P02AtanH2_exact : hsum (-q11EdgeS001G015082P02AtanDown ^ 2) 2 4 = q11EdgeS001G015082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G015082P02AtanDown = N3.frac (14072635319) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14072635319 : Int) * (14072635319 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (198039064821566231761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanDown) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P02AtanDown ^ 2) = (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanDown) := pow_two q11EdgeS001G015082P02AtanDown
  have hBridge8 : (q11EdgeS001G015082P02AtanDown ^ 2) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P02AtanDown ^ 2)) = N3.frac (-198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P02AtanH2 = N3.frac (298373378503759549265523409207748861435195531324822047117852172647801333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_15b4b328f6558b81
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P02AtanH3 = N3.frac (564040374670486376212102937727958032502257669535) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_96a1c492286ab375
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-198039064821566231761 : Int) * (564040374670486376212102937727958032502257669535 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-111702028321348955548890815424960694818625206461564110524931559101135 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P02AtanDown ^ 2)) * q11EdgeS001G015082P02AtanH3) = N3.frac (-111702028321348955548890815424960694818625206461564110524931559101135) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-111702028321348955548890815424960694818625206461564110524931559101135 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298373378503759549265523409207748861435195531324822047117852172647801333 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082P02AtanDown ^ 2)) * q11EdgeS001G015082P02AtanH3)) = N3.frac (298373378503759549265523409207748861435195531324822047117852172647801333) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298373378503759549265523409207748861435195531324822047117852172647801333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298373378503759549265523409207748861435195531324822047117852172647801333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082P02AtanDown ^ 2)) * q11EdgeS001G015082P02AtanH3)) = q11EdgeS001G015082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P02AtanDown ^ 2) 2 3 q11EdgeS001G015082P02AtanH3 q11EdgeS001G015082P02AtanH2 q11EdgeS001G015082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_995d1ccf59f110bf : q11EdgeS001G015082P02AtanH1 = N3.frac (37585335257814767120388137885114020947629299852774999746607331876772921641827089083294620771067) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G015082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P02AtanH1_exact : hsum (-q11EdgeS001G015082P02AtanDown ^ 2) 1 5 = q11EdgeS001G015082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G015082P02AtanDown = N3.frac (14072635319) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14072635319 : Int) * (14072635319 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (198039064821566231761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanDown) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P02AtanDown ^ 2) = (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanDown) := pow_two q11EdgeS001G015082P02AtanDown
  have hBridge8 : (q11EdgeS001G015082P02AtanDown ^ 2) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P02AtanDown ^ 2)) = N3.frac (-198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P02AtanH1 = N3.frac (37585335257814767120388137885114020947629299852774999746607331876772921641827089083294620771067) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_995d1ccf59f110bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P02AtanH2 = N3.frac (298373378503759549265523409207748861435195531324822047117852172647801333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_15b4b328f6558b81
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-198039064821566231761 : Int) * (298373378503759549265523409207748861435195531324822047117852172647801333 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-59089584846535753852738436691287468601836062171502165148543627296044777799373246974562737413 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P02AtanDown ^ 2)) * q11EdgeS001G015082P02AtanH2) = N3.frac (-59089584846535753852738436691287468601836062171502165148543627296044777799373246974562737413) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-59089584846535753852738436691287468601836062171502165148543627296044777799373246974562737413 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37585335257814767120388137885114020947629299852774999746607331876772921641827089083294620771067 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082P02AtanDown ^ 2)) * q11EdgeS001G015082P02AtanH2)) = N3.frac (37585335257814767120388137885114020947629299852774999746607331876772921641827089083294620771067) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37585335257814767120388137885114020947629299852774999746607331876772921641827089083294620771067 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37585335257814767120388137885114020947629299852774999746607331876772921641827089083294620771067 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082P02AtanDown ^ 2)) * q11EdgeS001G015082P02AtanH2)) = q11EdgeS001G015082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P02AtanDown ^ 2) 1 4 q11EdgeS001G015082P02AtanH2 q11EdgeS001G015082P02AtanH1 q11EdgeS001G015082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_edd9d0ea512dca94 : q11EdgeS001G015082P02AtanH0 = N3.frac (8525553602261216726986043247893443400942839326072583773068774828555742732903237227828143344188483455059050338705560853) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G015082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P02AtanH0_exact : hsum (-q11EdgeS001G015082P02AtanDown ^ 2) 0 6 = q11EdgeS001G015082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G015082P02AtanDown = N3.frac (14072635319) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14072635319 : Int) * (14072635319 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (198039064821566231761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanDown) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P02AtanDown ^ 2) = (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanDown) := pow_two q11EdgeS001G015082P02AtanDown
  have hBridge8 : (q11EdgeS001G015082P02AtanDown ^ 2) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P02AtanDown ^ 2)) = N3.frac (-198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P02AtanH0 = N3.frac (8525553602261216726986043247893443400942839326072583773068774828555742732903237227828143344188483455059050338705560853) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_edd9d0ea512dca94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P02AtanH1 = N3.frac (37585335257814767120388137885114020947629299852774999746607331876772921641827089083294620771067) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_995d1ccf59f110bf
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-198039064821566231761 : Int) * (37585335257814767120388137885114020947629299852774999746607331876772921641827089083294620771067 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-7443364645462677423136373793907963719741709687589520958777461801221388236627445206258691635031088403135035445258987 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P02AtanDown ^ 2)) * q11EdgeS001G015082P02AtanH1) = N3.frac (-7443364645462677423136373793907963719741709687589520958777461801221388236627445206258691635031088403135035445258987) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-7443364645462677423136373793907963719741709687589520958777461801221388236627445206258691635031088403135035445258987 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8525553602261216726986043247893443400942839326072583773068774828555742732903237227828143344188483455059050338705560853 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082P02AtanDown ^ 2)) * q11EdgeS001G015082P02AtanH1)) = N3.frac (8525553602261216726986043247893443400942839326072583773068774828555742732903237227828143344188483455059050338705560853) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8525553602261216726986043247893443400942839326072583773068774828555742732903237227828143344188483455059050338705560853 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8525553602261216726986043247893443400942839326072583773068774828555742732903237227828143344188483455059050338705560853 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082P02AtanDown ^ 2)) * q11EdgeS001G015082P02AtanH1)) = q11EdgeS001G015082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P02AtanDown ^ 2) 0 5 q11EdgeS001G015082P02AtanH1 q11EdgeS001G015082P02AtanH0 q11EdgeS001G015082P02AtanH1_exact hBridge33
theorem q11EdgeS001G015082P02AtanP0_exact : (q11EdgeS001G015082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G015082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G015082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ac75a0897281ab76 : q11EdgeS001G015082P02AtanP1 = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G015082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P02AtanP1_exact : (q11EdgeS001G015082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G015082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G015082P02AtanP1 = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ac75a0897281ab76
  have hBridge2 : q11EdgeS001G015082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082P02AtanDown = N3.frac (14072635319) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14072635319 : Int) * (14072635319 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (198039064821566231761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanDown) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P02AtanDown ^ 2) = (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanDown) := pow_two q11EdgeS001G015082P02AtanDown
  have hBridge10 : (q11EdgeS001G015082P02AtanDown ^ 2) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (198039064821566231761 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (198039064821566231761 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P02AtanP0 * (q11EdgeS001G015082P02AtanDown ^ 2)) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (198039064821566231761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (198039064821566231761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P02AtanP0 * (q11EdgeS001G015082P02AtanDown ^ 2)) = q11EdgeS001G015082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P02AtanDown ^ 2) 0 q11EdgeS001G015082P02AtanP0 q11EdgeS001G015082P02AtanP1 q11EdgeS001G015082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_24d87e41d0a3a973 : q11EdgeS001G015082P02AtanP2 = N3.frac (39219471195400511778882096577969165161121) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G015082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P02AtanP2_exact : (q11EdgeS001G015082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G015082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G015082P02AtanP2 = N3.frac (39219471195400511778882096577969165161121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_24d87e41d0a3a973
  have hBridge2 : q11EdgeS001G015082P02AtanP1 = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ac75a0897281ab76
  have hBridge3 : q11EdgeS001G015082P02AtanDown = N3.frac (14072635319) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14072635319 : Int) * (14072635319 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (198039064821566231761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanDown) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P02AtanDown ^ 2) = (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanDown) := pow_two q11EdgeS001G015082P02AtanDown
  have hBridge10 : (q11EdgeS001G015082P02AtanDown ^ 2) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (198039064821566231761 : Int) * (198039064821566231761 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (39219471195400511778882096577969165161121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P02AtanP1 * (q11EdgeS001G015082P02AtanDown ^ 2)) = N3.frac (39219471195400511778882096577969165161121) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39219471195400511778882096577969165161121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (39219471195400511778882096577969165161121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P02AtanP1 * (q11EdgeS001G015082P02AtanDown ^ 2)) = q11EdgeS001G015082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P02AtanDown ^ 2) 1 q11EdgeS001G015082P02AtanP1 q11EdgeS001G015082P02AtanP2 q11EdgeS001G015082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1bdd8674550b757a : q11EdgeS001G015082P02AtanP3 = N3.frac (7766987398333471619475065950005675432039212182217222392564081) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G015082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P02AtanP3_exact : (q11EdgeS001G015082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G015082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G015082P02AtanP3 = N3.frac (7766987398333471619475065950005675432039212182217222392564081) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1bdd8674550b757a
  have hBridge2 : q11EdgeS001G015082P02AtanP2 = N3.frac (39219471195400511778882096577969165161121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_24d87e41d0a3a973
  have hBridge3 : q11EdgeS001G015082P02AtanDown = N3.frac (14072635319) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14072635319 : Int) * (14072635319 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (198039064821566231761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanDown) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P02AtanDown ^ 2) = (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanDown) := pow_two q11EdgeS001G015082P02AtanDown
  have hBridge10 : (q11EdgeS001G015082P02AtanDown ^ 2) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39219471195400511778882096577969165161121 : Int) * (198039064821566231761 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (7766987398333471619475065950005675432039212182217222392564081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P02AtanP2 * (q11EdgeS001G015082P02AtanDown ^ 2)) = N3.frac (7766987398333471619475065950005675432039212182217222392564081) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7766987398333471619475065950005675432039212182217222392564081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (7766987398333471619475065950005675432039212182217222392564081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P02AtanP2 * (q11EdgeS001G015082P02AtanDown ^ 2)) = q11EdgeS001G015082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P02AtanDown ^ 2) 2 q11EdgeS001G015082P02AtanP2 q11EdgeS001G015082P02AtanP3 q11EdgeS001G015082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c6091e458f8b77c7 : q11EdgeS001G015082P02AtanP4 = N3.frac (1538166920846850448375409601766762790691963573127767367838560256275164693889976641) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G015082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P02AtanP4_exact : (q11EdgeS001G015082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G015082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G015082P02AtanP4 = N3.frac (1538166920846850448375409601766762790691963573127767367838560256275164693889976641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c6091e458f8b77c7
  have hBridge2 : q11EdgeS001G015082P02AtanP3 = N3.frac (7766987398333471619475065950005675432039212182217222392564081) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1bdd8674550b757a
  have hBridge3 : q11EdgeS001G015082P02AtanDown = N3.frac (14072635319) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14072635319 : Int) * (14072635319 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (198039064821566231761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanDown) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P02AtanDown ^ 2) = (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanDown) := pow_two q11EdgeS001G015082P02AtanDown
  have hBridge10 : (q11EdgeS001G015082P02AtanDown ^ 2) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7766987398333471619475065950005675432039212182217222392564081 : Int) * (198039064821566231761 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1538166920846850448375409601766762790691963573127767367838560256275164693889976641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P02AtanP3 * (q11EdgeS001G015082P02AtanDown ^ 2)) = N3.frac (1538166920846850448375409601766762790691963573127767367838560256275164693889976641) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1538166920846850448375409601766762790691963573127767367838560256275164693889976641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1538166920846850448375409601766762790691963573127767367838560256275164693889976641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P02AtanP3 * (q11EdgeS001G015082P02AtanDown ^ 2)) = q11EdgeS001G015082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P02AtanDown ^ 2) 3 q11EdgeS001G015082P02AtanP3 q11EdgeS001G015082P02AtanP4 q11EdgeS001G015082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_52d7a7462b3a77b3 : q11EdgeS001G015082P02AtanP5 = N3.frac (304617138543978351123813716007400980197081332308663480416949173250481275563343004454361193674682294801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G015082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P02AtanP5_exact : (q11EdgeS001G015082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G015082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G015082P02AtanP5 = N3.frac (304617138543978351123813716007400980197081332308663480416949173250481275563343004454361193674682294801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_52d7a7462b3a77b3
  have hBridge2 : q11EdgeS001G015082P02AtanP4 = N3.frac (1538166920846850448375409601766762790691963573127767367838560256275164693889976641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c6091e458f8b77c7
  have hBridge3 : q11EdgeS001G015082P02AtanDown = N3.frac (14072635319) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14072635319 : Int) * (14072635319 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (198039064821566231761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanDown) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P02AtanDown ^ 2) = (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanDown) := pow_two q11EdgeS001G015082P02AtanDown
  have hBridge10 : (q11EdgeS001G015082P02AtanDown ^ 2) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1538166920846850448375409601766762790691963573127767367838560256275164693889976641 : Int) * (198039064821566231761 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (304617138543978351123813716007400980197081332308663480416949173250481275563343004454361193674682294801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P02AtanP4 * (q11EdgeS001G015082P02AtanDown ^ 2)) = N3.frac (304617138543978351123813716007400980197081332308663480416949173250481275563343004454361193674682294801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (304617138543978351123813716007400980197081332308663480416949173250481275563343004454361193674682294801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (304617138543978351123813716007400980197081332308663480416949173250481275563343004454361193674682294801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P02AtanP4 * (q11EdgeS001G015082P02AtanDown ^ 2)) = q11EdgeS001G015082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P02AtanDown ^ 2) 4 q11EdgeS001G015082P02AtanP4 q11EdgeS001G015082P02AtanP5 q11EdgeS001G015082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7984b9699fa06e60 : q11EdgeS001G015082P02AtanP6 = N3.frac (60326093245870950136218180538821281402439551870134568068021022146487298745352762657353886146746565949500747712521691374561) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G015082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P02AtanP6_exact : (q11EdgeS001G015082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G015082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G015082P02AtanP6 = N3.frac (60326093245870950136218180538821281402439551870134568068021022146487298745352762657353886146746565949500747712521691374561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7984b9699fa06e60
  have hBridge2 : q11EdgeS001G015082P02AtanP5 = N3.frac (304617138543978351123813716007400980197081332308663480416949173250481275563343004454361193674682294801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_52d7a7462b3a77b3
  have hBridge3 : q11EdgeS001G015082P02AtanDown = N3.frac (14072635319) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14072635319 : Int) * (14072635319 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (198039064821566231761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanDown) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P02AtanDown ^ 2) = (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanDown) := pow_two q11EdgeS001G015082P02AtanDown
  have hBridge10 : (q11EdgeS001G015082P02AtanDown ^ 2) = N3.frac (198039064821566231761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (304617138543978351123813716007400980197081332308663480416949173250481275563343004454361193674682294801 : Int) * (198039064821566231761 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (60326093245870950136218180538821281402439551870134568068021022146487298745352762657353886146746565949500747712521691374561 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P02AtanP5 * (q11EdgeS001G015082P02AtanDown ^ 2)) = N3.frac (60326093245870950136218180538821281402439551870134568068021022146487298745352762657353886146746565949500747712521691374561) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60326093245870950136218180538821281402439551870134568068021022146487298745352762657353886146746565949500747712521691374561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (60326093245870950136218180538821281402439551870134568068021022146487298745352762657353886146746565949500747712521691374561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P02AtanP5 * (q11EdgeS001G015082P02AtanDown ^ 2)) = q11EdgeS001G015082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P02AtanDown ^ 2) 5 q11EdgeS001G015082P02AtanP5 q11EdgeS001G015082P02AtanP6 q11EdgeS001G015082P02AtanP5_exact hBridge19
def q11EdgeS001G015082P02AtanSeries : QI := ⟨((117847682228810725867640816724842134602986723498307262857426864367411772678026606705664435549430985735219097180138473371661859778847714024639400950816241 : Rat) / (45045 * 2 ^ 494)), ((117847682230906120572341611468545993977281465796210958442489344399640466609957146800029568268306422352191763253353333025695591663547345514447473539621391 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G015082P02AtanShifted : QI := ⟨((117847682228810725867640816724842134602986723498307262857426864367411772678026606705664435549430985735219097180138473371661859778847714024639400950816241 : Rat) / (45045 * 2 ^ 494)), ((117847682230906120572341611468545993977281465796210958442489344399640466609957146800029568268306422352191763253353333025695591663547345514447473539621391 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G015082P02AtanPositive : QI := ⟨((66778504288741045469969458325108003900870178439724971127080471880778426432254838684464742871471423651077298942733978518980078187027660262926339928284400825928106664813 : Rat) / (859165191650390625 * 2 ^ 494)), ((66778504288781011952441311898209898623042374397783159248548894271860083150167670248539145987072745935450890823302796605858278746063618950094928448062973336900855635091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G015082P02AtanValue : QI := ⟨((417716846837 : Rat) / 274877906944), ((835433693675 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f019a99cd87bf79d : q11EdgeS001G015082P02AtanSeries.lo = N3.frac (117847682228810725867640816724842134602986723498307262857426864367411772678026606705664435549430985735219097180138473371661859778847714024639400950816241) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G015082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9da36eab7f3dccd7 : q11EdgeS001G015082P02AtanSeries.hi = N3.frac (117847682230906120572341611468545993977281465796210958442489344399640466609957146800029568268306422352191763253353333025695591663547345514447473539621391) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G015082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P02AtanSeries_exact : atser q11EdgeS001G015082P02AtanRatio = q11EdgeS001G015082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G015082P02AtanRatio q11EdgeS001G015082P02AtanDown q11EdgeS001G015082P02AtanUp q11EdgeS001G015082P02AtanH0 q11EdgeS001G015082P02AtanP6 q11EdgeS001G015082P02AtanSeries
    q11EdgeS001G015082P02AtanDown_exact q11EdgeS001G015082P02AtanUp_exact q11EdgeS001G015082P02AtanH0_exact q11EdgeS001G015082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P02AtanDown = N3.frac (14072635319) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G015082P02AtanUp = N3.frac (56290541277) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G015082P02AtanH0 = N3.frac (8525553602261216726986043247893443400942839326072583773068774828555742732903237227828143344188483455059050338705560853) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_edd9d0ea512dca94
  have hBridge7 : q11EdgeS001G015082P02AtanP6 = N3.frac (60326093245870950136218180538821281402439551870134568068021022146487298745352762657353886146746565949500747712521691374561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7984b9699fa06e60
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (14072635319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14072635319 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G015082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (14072635319 : Int) * (8525553602261216726986043247893443400942839326072583773068774828555742732903237227828143344188483455059050338705560853 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (119977006737208876776097372630366743952635678600231199962473921668391714943331679621769979687621625662711141027066788401631567107 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanH0) = N3.frac (119977006737208876776097372630366743952635678600231199962473921668391714943331679621769979687621625662711141027066788401631567107) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14072635319 : Int) * (60326093245870950136218180538821281402439551870134568068021022146487298745352762657353886146746565949500747712521691374561 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (848947110469130883803031828540534815292808690410188223876842230693138352108755674886102593270610540922906992676141212591264786719959 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanP6) = N3.frac (848947110469130883803031828540534815292808690410188223876842230693138352108755674886102593270610540922906992676141212591264786719959) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (848947110469130883803031828540534815292808690410188223876842230693138352108755674886102593270610540922906992676141212591264786719959 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (848947110469130883803031828540534815292808690410188223876842230693138352108755674886102593270610540922906992676141212591264786719959 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanP6) / (13 : Rat)) = N3.frac (848947110469130883803031828540534815292808690410188223876842230693138352108755674886102593270610540922906992676141212591264786719959) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((119977006737208876776097372630366743952635678600231199962473921668391714943331679621769979687621625662711141027066788401631567107 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (848947110469130883803031828540534815292808690410188223876842230693138352108755674886102593270610540922906992676141212591264786719959 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (117847682228810725867640816724842134602986723498307262857426864367411772678026606705664435549430985735219097180138473371661859778847714024639400950816241 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanH0) - ((q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanP6) / (13 : Rat))) = N3.frac (117847682228810725867640816724842134602986723498307262857426864367411772678026606705664435549430985735219097180138473371661859778847714024639400950816241) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((119977006737208876776097372630366743952635678600231199962473921668391714943331679621769979687621625662711141027066788401631567107 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (848947110469130883803031828540534815292808690410188223876842230693138352108755674886102593270610540922906992676141212591264786719959 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (117847682228810731750844292275919159357997295284213532836591088910016164144543265409113215663107812695910068545469521967407319024506317282104372920132111 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanH0) + ((q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanP6) / (13 : Rat))) = N3.frac (117847682228810731750844292275919159357997295284213532836591088910016164144543265409113215663107812695910068545469521967407319024506317282104372920132111) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((56290541277 : Int) * 274877906944 - (14072635319 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G015082P02AtanUp - q11EdgeS001G015082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((117847682228810731750844292275919159357997295284213532836591088910016164144543265409113215663107812695910068545469521967407319024506317282104372920132111 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (117847682230906120572341611468545993977281465796210958442489344399640466609957146800029568268306422352191763253353333025695591663547345514447473539621391 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanH0) + ((q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G015082P02AtanUp - q11EdgeS001G015082P02AtanDown)) = N3.frac (117847682230906120572341611468545993977281465796210958442489344399640466609957146800029568268306422352191763253353333025695591663547345514447473539621391) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G015082P02AtanSeries.lo = N3.frac (117847682228810725867640816724842134602986723498307262857426864367411772678026606705664435549430985735219097180138473371661859778847714024639400950816241) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f019a99cd87bf79d
  have hBridge52 : q11EdgeS001G015082P02AtanSeries.hi = N3.frac (117847682230906120572341611468545993977281465796210958442489344399640466609957146800029568268306422352191763253353333025695591663547345514447473539621391) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9da36eab7f3dccd7
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (117847682228810725867640816724842134602986723498307262857426864367411772678026606705664435549430985735219097180138473371661859778847714024639400950816241 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (117847682228810725867640816724842134602986723498307262857426864367411772678026606705664435549430985735219097180138473371661859778847714024639400950816241 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanH0) - ((q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanP6) / (13 : Rat))) = q11EdgeS001G015082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (117847682230906120572341611468545993977281465796210958442489344399640466609957146800029568268306422352191763253353333025695591663547345514447473539621391 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (117847682230906120572341611468545993977281465796210958442489344399640466609957146800029568268306422352191763253353333025695591663547345514447473539621391 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanH0) + ((q11EdgeS001G015082P02AtanDown * q11EdgeS001G015082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G015082P02AtanUp - q11EdgeS001G015082P02AtanDown)) = q11EdgeS001G015082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4991ee9504158906 : q11EdgeS001G015082P02AtanShifted.lo = N3.frac (117847682228810725867640816724842134602986723498307262857426864367411772678026606705664435549430985735219097180138473371661859778847714024639400950816241) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G015082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_33ee1bdaf92b144f : q11EdgeS001G015082P02AtanShifted.hi = N3.frac (117847682230906120572341611468545993977281465796210958442489344399640466609957146800029568268306422352191763253353333025695591663547345514447473539621391) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G015082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P02AtanShifted_exact : atanS q11EdgeS001G015082P02AtanReduced = q11EdgeS001G015082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G015082P02AtanReduced q11EdgeS001G015082P02AtanRatio q11EdgeS001G015082P02AtanIndex q11EdgeS001G015082P02AtanSeries q11EdgeS001G015082P02AtanShifted
    q11EdgeS001G015082P02AtanIndex_exact q11EdgeS001G015082P02AtanRatio_exact q11EdgeS001G015082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P02AtanSeries.lo = N3.frac (117847682228810725867640816724842134602986723498307262857426864367411772678026606705664435549430985735219097180138473371661859778847714024639400950816241) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f019a99cd87bf79d
  have hBridge5 : q11EdgeS001G015082P02AtanSeries.hi = N3.frac (117847682230906120572341611468545993977281465796210958442489344399640466609957146800029568268306422352191763253353333025695591663547345514447473539621391) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9da36eab7f3dccd7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (117847682228810725867640816724842134602986723498307262857426864367411772678026606705664435549430985735219097180138473371661859778847714024639400950816241 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (117847682228810725867640816724842134602986723498307262857426864367411772678026606705664435549430985735219097180138473371661859778847714024639400950816241 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G015082P02AtanSeries.lo) = N3.frac (117847682228810725867640816724842134602986723498307262857426864367411772678026606705664435549430985735219097180138473371661859778847714024639400950816241) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (117847682230906120572341611468545993977281465796210958442489344399640466609957146800029568268306422352191763253353333025695591663547345514447473539621391 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (117847682230906120572341611468545993977281465796210958442489344399640466609957146800029568268306422352191763253353333025695591663547345514447473539621391 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G015082P02AtanSeries.hi) = N3.frac (117847682230906120572341611468545993977281465796210958442489344399640466609957146800029568268306422352191763253353333025695591663547345514447473539621391) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G015082P02AtanShifted.lo = N3.frac (117847682228810725867640816724842134602986723498307262857426864367411772678026606705664435549430985735219097180138473371661859778847714024639400950816241) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4991ee9504158906
  have hBridge17 : q11EdgeS001G015082P02AtanShifted.hi = N3.frac (117847682230906120572341611468545993977281465796210958442489344399640466609957146800029568268306422352191763253353333025695591663547345514447473539621391) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_33ee1bdaf92b144f
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (117847682228810725867640816724842134602986723498307262857426864367411772678026606705664435549430985735219097180138473371661859778847714024639400950816241 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (117847682228810725867640816724842134602986723498307262857426864367411772678026606705664435549430985735219097180138473371661859778847714024639400950816241 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G015082P02AtanSeries.lo) = q11EdgeS001G015082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (117847682230906120572341611468545993977281465796210958442489344399640466609957146800029568268306422352191763253353333025695591663547345514447473539621391 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (117847682230906120572341611468545993977281465796210958442489344399640466609957146800029568268306422352191763253353333025695591663547345514447473539621391 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G015082P02AtanSeries.hi) = q11EdgeS001G015082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G015082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9cb66ad258cce09f : q11EdgeS001G015082P02AtanPositive.lo = N3.frac (66778504288741045469969458325108003900870178439724971127080471880778426432254838684464742871471423651077298942733978518980078187027660262926339928284400825928106664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G015082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b215e72613f85a5a : q11EdgeS001G015082P02AtanPositive.hi = N3.frac (66778504288781011952441311898209898623042374397783159248548894271860083150167670248539145987072745935450890823302796605858278746063618950094928448062973336900855635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G015082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P02AtanPositive_exact : atanP q11EdgeS001G015082P02AtanMagnitude = q11EdgeS001G015082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G015082P02AtanMagnitude q11EdgeS001G015082P02AtanReduced q11EdgeS001G015082P02AtanShifted q11EdgeS001G015082P02AtanPositive
    q11EdgeS001G015082P02AtanReduced_exact q11EdgeS001G015082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P02AtanMagnitude = N3.frac (9526101960948560492941) (487697830650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt7 : (1 : Int) * 487697830650000000000 < (9526101960948560492941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9038404130298560492940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G015082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G015082P02AtanShifted.lo = N3.frac (117847682228810725867640816724842134602986723498307262857426864367411772678026606705664435549430985735219097180138473371661859778847714024639400950816241) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4991ee9504158906
  have hBridge24 : q11EdgeS001G015082P02AtanShifted.hi = N3.frac (117847682230906120572341611468545993977281465796210958442489344399640466609957146800029568268306422352191763253353333025695591663547345514447473539621391) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_33ee1bdaf92b144f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (117847682230906120572341611468545993977281465796210958442489344399640466609957146800029568268306422352191763253353333025695591663547345514447473539621391 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66778504288741045469969458325108003900870178439724971127080471880778426432254838684464742871471423651077298942733978518980078187027660262926339928284400825928106664813 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082P02AtanShifted.hi) = N3.frac (66778504288741045469969458325108003900870178439724971127080471880778426432254838684464742871471423651077298942733978518980078187027660262926339928284400825928106664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (117847682228810725867640816724842134602986723498307262857426864367411772678026606705664435549430985735219097180138473371661859778847714024639400950816241 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66778504288781011952441311898209898623042374397783159248548894271860083150167670248539145987072745935450890823302796605858278746063618950094928448062973336900855635091 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082P02AtanShifted.lo) = N3.frac (66778504288781011952441311898209898623042374397783159248548894271860083150167670248539145987072745935450890823302796605858278746063618950094928448062973336900855635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G015082P02AtanPositive.lo = N3.frac (66778504288741045469969458325108003900870178439724971127080471880778426432254838684464742871471423651077298942733978518980078187027660262926339928284400825928106664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9cb66ad258cce09f
  have hBridge46 : q11EdgeS001G015082P02AtanPositive.hi = N3.frac (66778504288781011952441311898209898623042374397783159248548894271860083150167670248539145987072745935450890823302796605858278746063618950094928448062973336900855635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b215e72613f85a5a
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (66778504288741045469969458325108003900870178439724971127080471880778426432254838684464742871471423651077298942733978518980078187027660262926339928284400825928106664813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66778504288741045469969458325108003900870178439724971127080471880778426432254838684464742871471423651077298942733978518980078187027660262926339928284400825928106664813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082P02AtanShifted.hi) = q11EdgeS001G015082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (66778504288781011952441311898209898623042374397783159248548894271860083150167670248539145987072745935450890823302796605858278746063618950094928448062973336900855635091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66778504288781011952441311898209898623042374397783159248548894271860083150167670248539145987072745935450890823302796605858278746063618950094928448062973336900855635091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082P02AtanShifted.lo) = q11EdgeS001G015082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G015082P02AtanValue_exact : atanI q11EdgeS001G015082P02AtanArgument = q11EdgeS001G015082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G015082P02AtanArgument q11EdgeS001G015082P02AtanMagnitude q11EdgeS001G015082P02AtanPositive q11EdgeS001G015082P02AtanValue
    q11EdgeS001G015082P02AtanMagnitude_exact q11EdgeS001G015082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P02AtanArgument = N3.frac (9526101960948560492941) (487697830650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt7 : (0 : Int) * 487697830650000000000 ≤ (9526101960948560492941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9526101960948560492941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G015082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082P02AtanPositive.lo = N3.frac (66778504288741045469969458325108003900870178439724971127080471880778426432254838684464742871471423651077298942733978518980078187027660262926339928284400825928106664813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9cb66ad258cce09f
  have hBridge10 : q11EdgeS001G015082P02AtanPositive.hi = N3.frac (66778504288781011952441311898209898623042374397783159248548894271860083150167670248539145987072745935450890823302796605858278746063618950094928448062973336900855635091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b215e72613f85a5a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1670867387348 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (66778504288741045469969458325108003900870178439724971127080471880778426432254838684464742871471423651077298942733978518980078187027660262926339928284400825928106664813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2434121660237478820362816081581055178199899945982737408565341827422473155109129317440677489306236908505243131719272311817240017715638061660981636251384978296052645888 rfl
  have hInt13 : (66778504288741045469969458325108003900870178439724971127080471880778426432254838684464742871471423651077298942733978518980078187027660262926339928284400825928106664813 : Int) * 1099511627776 < ((1670867387348 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 41509366917569980574194698673429312397564351096624645557200509812054048712120977669534068889598449291774258153394403103284464377432343441970843669348615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G015082P02AtanPositive.lo) = N3.frac (1670867387348) 1099511627776 := root129_rdn_cert (1670867387348 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1670867387350 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (66778504288781011952441311898209898623042374397783159248548894271860083150167670248539145987072745935450890823302796605858278746063618950094928448062973336900855635091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2434245281538713690991376811905144015441894464348069043717933435129041580638034740881697059992327820343901338486079812135657067990384476113788955946226466087675887615 rfl
  have hInt17 : (66778504288781011952441311898209898623042374397783159248548894271860083150167670248539145987072745935450890823302796605858278746063618950094928448062973336900855635091 : Int) * 1099511627776 ≤ (1670867387350 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 41509243296268745703566137943105223560322356578259313922047918204347480286592072246093049318912358379935599946627595602966047327157597027518036349653773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G015082P02AtanPositive.hi) = N3.frac (1670867387350) 1099511627776 := root129_rup_cert (1670867387350 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G015082P02AtanValue.lo = N3.frac (417716846837) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G015082P02AtanValue.hi = N3.frac (835433693675) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1670867387348 : Int) * 274877906944 = (417716846837 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G015082P02AtanPositive.lo) = q11EdgeS001G015082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1670867387350 : Int) * 549755813888 = (835433693675 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G015082P02AtanPositive.hi) = q11EdgeS001G015082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G015082P02 : EV := ⟨⟨((-581525637435 : Rat) / 1099511627776), ((-72690704679 : Rat) / 137438953472)⟩, ⟨((708188745807 : Rat) / 1099511627776), ((44261796613 : Rat) / 68719476736)⟩, ⟨((417716846837 : Rat) / 274877906944), ((835433693675 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G015082P02AtU_exact : edge q11EdgeS001G015082P02U q11EdgeS001G015082Y = q11EdgeS001G015082P02 := by
  refine q11Edge082_exact q11EdgeS001G015082P02U q11EdgeS001G015082Y q11EdgeS001G015082P02LogArgument q11EdgeS001G015082P02AtanArgument q11EdgeS001G015082P02LogValue q11EdgeS001G015082P02AtanValue q11EdgeS001G015082P02
    q11EdgeS001G015082P02LogArgument_exact q11EdgeS001G015082P02AtanArgument_exact q11EdgeS001G015082P02LogValue_exact q11EdgeS001G015082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P02U = N3.frac (9526101960948560492941) (5009071115120639045000) := rfl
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
  have hInt18 : (0 : Int) * 5009071115120639045000 ≤ (9526101960948560492941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9526101960948560492941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G015082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001814223024127809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001814223024127808 rfl
  have hInt22 : (0 : Int) * 1001814223024127809 ≤ (97539566130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97539566130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G015082P02LogValue.lo = N3.frac (708188745807) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G015082P02LogValue.hi = N3.frac (44261796613) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (708188745807 : Int) * (1099511627776 : Int) = (708188745807 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P02LogValue.lo) = N3.frac (708188745807) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (44261796613 : Int) * (68719476736 : Int) = (44261796613 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P02LogValue.hi) = N3.frac (44261796613) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G015082P02AtanValue.lo = N3.frac (417716846837) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G015082P02AtanValue.hi = N3.frac (835433693675) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((708188745807 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-391322881969 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P02LogValue.lo) - (1 : Rat)) = N3.frac (-391322881969) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5507531935432037322981292113920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9526101960948560492941 : Int) * (-391322881969 : Int) * (5507531935432037322981292113920000 : Int) = (-3727781673288932985059607400680829 : Int) * 5009071115120639045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P02LogValue.lo) - (1 : Rat))) = N3.frac (-3727781673288932985059607400680829) (5507531935432037322981292113920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2151379662278139579289567232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (97539566130000000 : Int) * (417716846837 : Int) * (2151379662278139579289567232 : Int) = (318311875044317522115703125 : Int) * 1001814223024127809 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G015082Y * q11EdgeS001G015082P02AtanValue.lo) = N3.frac (318311875044317522115703125) (2151379662278139579289567232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5507531935432037322981292113920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2151379662278139579289567232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5507531935432037322981292113920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3727781673288932985059607400680829 : Int) * 2151379662278139579289567232 + (318311875044317522115703125 : Int) * 5507531935432037322981292113920000) * (5507531935432037322981292113920000 : Int) = (-2912903273175480128443407400680829 : Int) * 5507531935432037322981292113920000 * 2151379662278139579289567232 := rfl
  have hBridge57 : ((q11EdgeS001G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P02AtanValue.lo)) = N3.frac (-2912903273175480128443407400680829) (5507531935432037322981292113920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((44261796613 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-24457680123 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P02LogValue.hi) - (1 : Rat)) = N3.frac (-24457680123) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344220745964502332686330757120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9526101960948560492941 : Int) * (-24457680123 : Int) * (344220745964502332686330757120000 : Int) = (-232986354579962930193666177511743 : Int) * 5009071115120639045000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS001G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P02LogValue.hi) - (1 : Rat))) = N3.frac (-232986354579962930193666177511743) (344220745964502332686330757120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4302759324556279158579134464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (97539566130000000 : Int) * (835433693675 : Int) * (4302759324556279158579134464 : Int) = (636623750089397072091796875 : Int) * 1001814223024127809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G015082Y * q11EdgeS001G015082P02AtanValue.hi) = N3.frac (636623750089397072091796875) (4302759324556279158579134464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344220745964502332686330757120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4302759324556279158579134464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344220745964502332686330757120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-232986354579962930193666177511743 : Int) * 4302759324556279158579134464 + (636623750089397072091796875 : Int) * 344220745964502332686330757120000) * (344220745964502332686330757120000 : Int) = (-182056454572811164426322427511743 : Int) * 344220745964502332686330757120000 * 4302759324556279158579134464 := rfl
  have hBridge77 : ((q11EdgeS001G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P02AtanValue.hi)) = N3.frac (-182056454572811164426322427511743) (344220745964502332686330757120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5507531935432037322981292113920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-581525637435 : Int) * 5507531935432037322981292113920000 ≤ (-2912903273175480128443407400680829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2524213852254442908763292168093696 rfl
  have hInt80 : (-2912903273175480128443407400680829 : Int) * 1099511627776 < ((-581525637435 : Int)+1) * 5507531935432037322981292113920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2983318083177594414217999945826303 rfl
  have hBridge81 : (rdn ((q11EdgeS001G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P02AtanValue.lo))) = N3.frac (-581525637435) 1099511627776 := root129_rdn_cert (-581525637435 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344220745964502332686330757120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-581525637432 : Int)-1) * 344220745964502332686330757120000 < (-182056454572811164426322427511743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190979295382167285229191987986431 rfl
  have hInt84 : (-182056454572811164426322427511743 : Int) * 1099511627776 ≤ (-581525637432 : Int) * 344220745964502332686330757120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153241450582335047457138769133568 rfl
  have hBridge85 : (rup ((q11EdgeS001G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P02AtanValue.hi))) = N3.frac (-581525637432) 1099511627776 := root129_rup_cert (-581525637432 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G015082P02.g.lo = N3.frac (-581525637435) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-581525637435 : Int) * 1099511627776 = (-581525637435 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P02AtanValue.lo))) = q11EdgeS001G015082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G015082P02.g.hi = N3.frac (-72690704679) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-581525637432 : Int) * 137438953472 = (-72690704679 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G015082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P02AtanValue.hi))) = q11EdgeS001G015082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G015082P02.l.lo = N3.frac (708188745807) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (708188745807 : Int) * 1099511627776 = (708188745807 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P02LogValue.lo) = q11EdgeS001G015082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G015082P02.l.hi = N3.frac (44261796613) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (44261796613 : Int) * 68719476736 = (44261796613 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P02LogValue.hi) = q11EdgeS001G015082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G015082P02.a.lo = N3.frac (417716846837) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (417716846837 : Int) * 274877906944 = (417716846837 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G015082P02AtanValue.lo = q11EdgeS001G015082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G015082P02.a.hi = N3.frac (835433693675) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (835433693675 : Int) * 549755813888 = (835433693675 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G015082P02AtanValue.hi = q11EdgeS001G015082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G015082P02_exact : edge (q11EdgeS001G015082X - pinnedEdge 2) q11EdgeS001G015082Y = q11EdgeS001G015082P02 := by
  rw [q11EdgeS001G015082P02U_exact]
  exact q11EdgeS001G015082P02AtU_exact

end Li2Lean.P0.Q11Data
end
