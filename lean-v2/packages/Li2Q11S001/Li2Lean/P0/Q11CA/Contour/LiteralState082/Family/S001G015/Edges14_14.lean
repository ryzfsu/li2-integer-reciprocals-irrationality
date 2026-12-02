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
def q11EdgeS001G015082E0U : Rat := ((12030637518508880015441 : Rat) / 5009071115120639045000)
def q11EdgeS001G015082E0LogArgument : Rat := ((144974088275774218415531286700991232398424481 : Rat) / 25090793436335922336315924129178512025000000)
def q11EdgeS001G015082E0AtanArgument : Rat := ((12030637518508880015441 : Rat) / 487697830650000000000)
theorem q11EdgeS001G015082E0U_exact : q11EdgeS001G015082X = q11EdgeS001G015082E0U := by
  have hBridge1 : q11EdgeS001G015082X = N3.frac (12030637518508880015441) (5009071115120639045000) := rfl
  have hBridge2 : q11EdgeS001G015082E0U = N3.frac (12030637518508880015441) (5009071115120639045000) := rfl
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12030637518508880015441 : Int) * 5009071115120639045000 = (12030637518508880015441 : Int) * 5009071115120639045000 := rfl
  have hBridge6 : q11EdgeS001G015082X = q11EdgeS001G015082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G015082E0LogArgument_exact : q11EdgeS001G015082E0U ^ 2 + q11EdgeS001G015082Y ^ 2 = q11EdgeS001G015082E0LogArgument := by
  have hBridge1 : q11EdgeS001G015082E0U = N3.frac (12030637518508880015441) (5009071115120639045000) := rfl
  have hInt2 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12030637518508880015441 : Int) * (12030637518508880015441 : Int) * (25090793436335922336315924129178512025000000 : Int) = (144736239101753502336108786700991232398424481 : Int) * 5009071115120639045000 * 5009071115120639045000 := rfl
  have hBridge6 : (q11EdgeS001G015082E0U * q11EdgeS001G015082E0U) = N3.frac (144736239101753502336108786700991232398424481) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E0U ^ 2) = (q11EdgeS001G015082E0U * q11EdgeS001G015082E0U) := pow_two q11EdgeS001G015082E0U
  have hBridge8 : (q11EdgeS001G015082E0U ^ 2) = N3.frac (144736239101753502336108786700991232398424481) (25090793436335922336315924129178512025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144736239101753502336108786700991232398424481 : Int) * 1003631737453436893452636965167140481 + (9513966960828643176900000000000000 : Int) * 25090793436335922336315924129178512025000000) * (25090793436335922336315924129178512025000000 : Int) = (144974088275774218415531286700991232398424481 : Int) * 25090793436335922336315924129178512025000000 * 1003631737453436893452636965167140481 := rfl
  have hBridge21 : ((q11EdgeS001G015082E0U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = N3.frac (144974088275774218415531286700991232398424481) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G015082E0LogArgument = N3.frac (144974088275774218415531286700991232398424481) (25090793436335922336315924129178512025000000) := rfl
  have hInt23 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144974088275774218415531286700991232398424481 : Int) * 25090793436335922336315924129178512025000000 = (144974088275774218415531286700991232398424481 : Int) * 25090793436335922336315924129178512025000000 := rfl
  have hBridge26 : ((q11EdgeS001G015082E0U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = q11EdgeS001G015082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G015082E0AtanArgument_exact : q11EdgeS001G015082E0U / q11EdgeS001G015082Y = q11EdgeS001G015082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G015082E0U = N3.frac (12030637518508880015441) (5009071115120639045000) := rfl
  have hBridge2 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (97539566130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12030637518508880015441 : Int) * 1001814223024127809 * (487697830650000000000 : Int) = (12030637518508880015441 : Int) * 5009071115120639045000 * (97539566130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G015082E0U / q11EdgeS001G015082Y) = N3.frac (12030637518508880015441) (487697830650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G015082E0AtanArgument = N3.frac (12030637518508880015441) (487697830650000000000) := rfl
  have hInt10 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12030637518508880015441 : Int) * 487697830650000000000 = (12030637518508880015441 : Int) * 487697830650000000000 := rfl
  have hBridge13 : (q11EdgeS001G015082E0U / q11EdgeS001G015082Y) = q11EdgeS001G015082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G015082E0LogK : Int := 3
def q11EdgeS001G015082E0LogDown : Rat := ((397059722797 : Rat) / 549755813888)
def q11EdgeS001G015082E0LogUp : Rat := ((794119445595 : Rat) / 1099511627776)
def q11EdgeS001G015082E0LogY : Rat := ((-152696091091 : Rat) / 946815536685)
theorem q11EdgeS001G015082E0LogK_exact : logRed q11EdgeS001G015082E0LogArgument = q11EdgeS001G015082E0LogK := by
  have hBridge1 : q11EdgeS001G015082E0LogArgument = N3.frac (144974088275774218415531286700991232398424481) (25090793436335922336315924129178512025000000) := rfl
  have hInt2 : (25090793436335922336315924129178512025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10172117061867321354000038253470121033813921 : Int) * 144974088275774218415531286700991232398424481 + (-58774283109877439595580119888665218115938517 : Int) * 25090793436335922336315924129178512025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G015082E0LogArgument.num = (144974088275774218415531286700991232398424481 : Int) ∧ q11EdgeS001G015082E0LogArgument.den = (25090793436335922336315924129178512025000000 : Nat) := N3.canonical hInt2 (10172117061867321354000038253470121033813921) (-58774283109877439595580119888665218115938517) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 144974088275774218415531286700991232398424481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (144974088275774218415531286700991232398424481 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 144974088275774218415531286700991232398424481 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (144974088275774218415531286700991232398424481 : Int) * 1 * (100363173745343689345263696516714048100000000 : Int) = (144974088275774218415531286700991232398424481 : Int) * 25090793436335922336315924129178512025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G015082E0LogArgument / pow2z (2 : Int)) = N3.frac (144974088275774218415531286700991232398424481) (100363173745343689345263696516714048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100363173745343689345263696516714048100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100363173745343689345263696516714048099999999 rfl
  have hInt41 : (4 : Int) * 100363173745343689345263696516714048100000000 < (144974088275774218415531286700991232398424481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33469569845947897865539074036117504795273442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G015082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G015082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G015082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 144974088275774218415531286700991232398424481 : Int) - (Nat.log2 25090793436335922336315924129178512025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G015082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G015082E0LogDown_exact : rdn (q11EdgeS001G015082E0LogArgument / pow2z q11EdgeS001G015082E0LogK) = q11EdgeS001G015082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G015082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G015082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082E0LogArgument = N3.frac (144974088275774218415531286700991232398424481) (25090793436335922336315924129178512025000000) := rfl
  have hInt10 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200726347490687378690527393033428096200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144974088275774218415531286700991232398424481 : Int) * 1 * (200726347490687378690527393033428096200000000 : Int) = (144974088275774218415531286700991232398424481 : Int) * 25090793436335922336315924129178512025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082E0LogArgument / pow2z q11EdgeS001G015082E0LogK) = N3.frac (144974088275774218415531286700991232398424481) (200726347490687378690527393033428096200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200726347490687378690527393033428096200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (794119445594 : Int) * 200726347490687378690527393033428096200000000 ≤ (144974088275774218415531286700991232398424481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24773833020217545286553263489111539317984256 rfl
  have hInt18 : (144974088275774218415531286700991232398424481 : Int) * 1099511627776 < ((794119445594 : Int)+1) * 200726347490687378690527393033428096200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175952514470469833403974129544316556882015743 rfl
  have hBridge19 : (rdn (q11EdgeS001G015082E0LogArgument / pow2z q11EdgeS001G015082E0LogK)) = N3.frac (794119445594) 1099511627776 := root129_rdn_cert (794119445594 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082E0LogDown = N3.frac (397059722797) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794119445594 : Int) * 549755813888 = (397059722797 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G015082E0LogArgument / pow2z q11EdgeS001G015082E0LogK)) = q11EdgeS001G015082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082E0LogUp_exact : rup (q11EdgeS001G015082E0LogArgument / pow2z q11EdgeS001G015082E0LogK) = q11EdgeS001G015082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G015082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G015082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082E0LogArgument = N3.frac (144974088275774218415531286700991232398424481) (25090793436335922336315924129178512025000000) := rfl
  have hInt10 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200726347490687378690527393033428096200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144974088275774218415531286700991232398424481 : Int) * 1 * (200726347490687378690527393033428096200000000 : Int) = (144974088275774218415531286700991232398424481 : Int) * 25090793436335922336315924129178512025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082E0LogArgument / pow2z q11EdgeS001G015082E0LogK) = N3.frac (144974088275774218415531286700991232398424481) (200726347490687378690527393033428096200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200726347490687378690527393033428096200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((794119445595 : Int)-1) * 200726347490687378690527393033428096200000000 < (144974088275774218415531286700991232398424481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24773833020217545286553263489111539317984255 rfl
  have hInt18 : (144974088275774218415531286700991232398424481 : Int) * 1099511627776 ≤ (794119445595 : Int) * 200726347490687378690527393033428096200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175952514470469833403974129544316556882015744 rfl
  have hBridge19 : (rup (q11EdgeS001G015082E0LogArgument / pow2z q11EdgeS001G015082E0LogK)) = N3.frac (794119445595) 1099511627776 := root129_rup_cert (794119445595 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082E0LogUp = N3.frac (794119445595) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794119445595 : Int) * 1099511627776 = (794119445595 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G015082E0LogArgument / pow2z q11EdgeS001G015082E0LogK)) = q11EdgeS001G015082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082E0LogY_exact : logCoordinate q11EdgeS001G015082E0LogDown = q11EdgeS001G015082E0LogY := by
  have hBridge1 : q11EdgeS001G015082E0LogDown = N3.frac (397059722797) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((397059722797 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-152696091091 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G015082E0LogDown - (1 : Rat)) = N3.frac (-152696091091) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((397059722797 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (946815536685 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G015082E0LogDown + (1 : Rat)) = N3.frac (946815536685) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-152696091091 : Int) * 549755813888 * (946815536685 : Int) = (-152696091091 : Int) * 549755813888 * (946815536685 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G015082E0LogDown - (1 : Rat)) / (q11EdgeS001G015082E0LogDown + (1 : Rat))) = N3.frac (-152696091091) (946815536685) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G015082E0LogDown = ((q11EdgeS001G015082E0LogDown - (1 : Rat)) / (q11EdgeS001G015082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G015082E0LogDown = N3.frac (-152696091091) (946815536685) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G015082E0LogY = N3.frac (-152696091091) (946815536685) := rfl
  have hInt23 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-152696091091 : Int) * 946815536685 = (-152696091091 : Int) * 946815536685 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G015082E0LogDown = q11EdgeS001G015082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G015082E0LogH0 : Rat := ((14991032817096876311858302084908971603504457047992697366469785071287768747884076649384414806174229655007968995276175244244 : Rat) / 14860151215033487020265088610320368480434209921763031619687724336145372196738519358210795522523222065143590836072177734375)
def q11EdgeS001G015082E0LogH1 : Rat := ((5613358288935666204200491482649640671383352825948250834784527612204677034822435508545712924098149 : Rat) / 16576486226508952377384605520624133888936438860223374287050894268215912308050229339688748218359375)
def q11EdgeS001G015082E0LogH2 : Rat := ((3768335797544468720477044441818052337164891213416915019594832589142431904 : Rat) / 18491056493399336975693985575778813532766439118091194856955419935737984375)
def q11EdgeS001G015082E0LogH3 : Rat := ((3007557446984967582281484035197339225648503002509 : Rat) / 20626758021569857073215597127213847923046153249375)
def q11EdgeS001G015082E0LogH4 : Rat := ((372996338211088485733852 : Rat) / 3287018755196383462893825)
def q11EdgeS001G015082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082E0LogP1 : Rat := ((23316096234470969570281 : Rat) / 896459660508104580789225)
def q11EdgeS001G015082E0LogP2 : Rat := ((543640343615111326404136657179638669798418961 : Rat) / 803639922918306119735672615345994074923876100625)
def q11EdgeS001G015082E0LogP3 : Rat := ((12675570568670801202082059637942054420740380113464104704955372498041 : Rat) / 720430772470104038014051386069304423354536589016540059361899478015765625)
def q11EdgeS001G015082E0LogP4 : Rat := ((295544823205956314317421561726680704459828812068983317601294429254852154554278655284319521 : Rat) / 645837125708141001716283331972368852815705410138573024170814062398022557456502441806055125390625)
def q11EdgeS001G015082E0LogP5 : Rat := ((6890951539469786445009036518079593111334620297118255615579318735093477128065319377325922198209970408682869755401 : Rat) / 578966930455850143646691764038455914822112074873884348819002246862806708963838416553667358020385275265334707898916015625)
def q11EdgeS001G015082E0LogP6 : Rat := ((160670089241353418572630725187752818421523265478459514722790390677508372577186636237047185028298704659715089075004854379741100548837681 : Rat) / 519020497921870814274558580384274733102198605045792306113809118079461776821401307958190990236904431644593974389777414923427376915936054931640625)
theorem q11EdgeS001G015082E0LogH6_exact : hsum (q11EdgeS001G015082E0LogY ^ 2) 6 0 = q11EdgeS001G015082E0LogH6 := by
  have hBridge1 : q11EdgeS001G015082E0LogY = N3.frac (-152696091091) (946815536685) := rfl
  have hInt2 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152696091091 : Int) * (-152696091091 : Int) * (896459660508104580789225 : Int) = (23316096234470969570281 : Int) * 946815536685 * 946815536685 := rfl
  have hBridge6 : (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) = N3.frac (23316096234470969570281) (896459660508104580789225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E0LogY ^ 2) = (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) := pow_two q11EdgeS001G015082E0LogY
  have hBridge8 : (q11EdgeS001G015082E0LogY ^ 2) = N3.frac (23316096234470969570281) (896459660508104580789225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G015082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G015082E0LogH5_exact : hsum (q11EdgeS001G015082E0LogY ^ 2) 5 1 = q11EdgeS001G015082E0LogH5 := by
  have hBridge1 : q11EdgeS001G015082E0LogY = N3.frac (-152696091091) (946815536685) := rfl
  have hInt2 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152696091091 : Int) * (-152696091091 : Int) * (896459660508104580789225 : Int) = (23316096234470969570281 : Int) * 946815536685 * 946815536685 := rfl
  have hBridge6 : (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) = N3.frac (23316096234470969570281) (896459660508104580789225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E0LogY ^ 2) = (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) := pow_two q11EdgeS001G015082E0LogY
  have hBridge8 : (q11EdgeS001G015082E0LogY ^ 2) = N3.frac (23316096234470969570281) (896459660508104580789225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23316096234470969570281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 896459660508104580789225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G015082E0LogY ^ 2) * q11EdgeS001G015082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082E0LogY ^ 2) * q11EdgeS001G015082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082E0LogY ^ 2) * q11EdgeS001G015082E0LogH6)) = q11EdgeS001G015082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082E0LogY ^ 2) 5 0 q11EdgeS001G015082E0LogH6 q11EdgeS001G015082E0LogH5 q11EdgeS001G015082E0LogH6_exact hBridge32
theorem q11EdgeS001G015082E0LogH4_exact : hsum (q11EdgeS001G015082E0LogY ^ 2) 4 2 = q11EdgeS001G015082E0LogH4 := by
  have hBridge1 : q11EdgeS001G015082E0LogY = N3.frac (-152696091091) (946815536685) := rfl
  have hInt2 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152696091091 : Int) * (-152696091091 : Int) * (896459660508104580789225 : Int) = (23316096234470969570281 : Int) * 946815536685 * 946815536685 := rfl
  have hBridge6 : (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) = N3.frac (23316096234470969570281) (896459660508104580789225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E0LogY ^ 2) = (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) := pow_two q11EdgeS001G015082E0LogY
  have hBridge8 : (q11EdgeS001G015082E0LogY ^ 2) = N3.frac (23316096234470969570281) (896459660508104580789225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082E0LogH4 = N3.frac (372996338211088485733852) (3287018755196383462893825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9861056265589150388681475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23316096234470969570281 : Int) * (1 : Int) * (9861056265589150388681475 : Int) = (23316096234470969570281 : Int) * 896459660508104580789225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G015082E0LogY ^ 2) * q11EdgeS001G015082E0LogH5) = N3.frac (23316096234470969570281) (9861056265589150388681475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9861056265589150388681475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3287018755196383462893825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9861056265589150388681475 + (23316096234470969570281 : Int) * 9) * (3287018755196383462893825 : Int) = (372996338211088485733852 : Int) * 9 * 9861056265589150388681475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082E0LogY ^ 2) * q11EdgeS001G015082E0LogH5)) = N3.frac (372996338211088485733852) (3287018755196383462893825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3287018755196383462893825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3287018755196383462893825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (372996338211088485733852 : Int) * 3287018755196383462893825 = (372996338211088485733852 : Int) * 3287018755196383462893825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082E0LogY ^ 2) * q11EdgeS001G015082E0LogH5)) = q11EdgeS001G015082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082E0LogY ^ 2) 4 1 q11EdgeS001G015082E0LogH5 q11EdgeS001G015082E0LogH4 q11EdgeS001G015082E0LogH5_exact hBridge32
theorem q11EdgeS001G015082E0LogH3_exact : hsum (q11EdgeS001G015082E0LogY ^ 2) 3 3 = q11EdgeS001G015082E0LogH3 := by
  have hBridge1 : q11EdgeS001G015082E0LogY = N3.frac (-152696091091) (946815536685) := rfl
  have hInt2 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152696091091 : Int) * (-152696091091 : Int) * (896459660508104580789225 : Int) = (23316096234470969570281 : Int) * 946815536685 * 946815536685 := rfl
  have hBridge6 : (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) = N3.frac (23316096234470969570281) (896459660508104580789225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E0LogY ^ 2) = (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) := pow_two q11EdgeS001G015082E0LogY
  have hBridge8 : (q11EdgeS001G015082E0LogY ^ 2) = N3.frac (23316096234470969570281) (896459660508104580789225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082E0LogH3 = N3.frac (3007557446984967582281484035197339225648503002509) (20626758021569857073215597127213847923046153249375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082E0LogH4 = N3.frac (372996338211088485733852) (3287018755196383462893825) := rfl
  have hInt19 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3287018755196383462893825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2946679717367122439030799589601978274720879035625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23316096234470969570281 : Int) * (372996338211088485733852 : Int) * (2946679717367122439030799589601978274720879035625 : Int) = (8696818516835020464383492227908707275374852412 : Int) * 896459660508104580789225 * 3287018755196383462893825 := rfl
  have hBridge23 : ((q11EdgeS001G015082E0LogY ^ 2) * q11EdgeS001G015082E0LogH4) = N3.frac (8696818516835020464383492227908707275374852412) (2946679717367122439030799589601978274720879035625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2946679717367122439030799589601978274720879035625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20626758021569857073215597127213847923046153249375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2946679717367122439030799589601978274720879035625 + (8696818516835020464383492227908707275374852412 : Int) * 7) * (20626758021569857073215597127213847923046153249375 : Int) = (3007557446984967582281484035197339225648503002509 : Int) * 7 * 2946679717367122439030799589601978274720879035625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082E0LogY ^ 2) * q11EdgeS001G015082E0LogH4)) = N3.frac (3007557446984967582281484035197339225648503002509) (20626758021569857073215597127213847923046153249375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20626758021569857073215597127213847923046153249375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20626758021569857073215597127213847923046153249375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3007557446984967582281484035197339225648503002509 : Int) * 20626758021569857073215597127213847923046153249375 = (3007557446984967582281484035197339225648503002509 : Int) * 20626758021569857073215597127213847923046153249375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082E0LogY ^ 2) * q11EdgeS001G015082E0LogH4)) = q11EdgeS001G015082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082E0LogY ^ 2) 3 2 q11EdgeS001G015082E0LogH4 q11EdgeS001G015082E0LogH3 q11EdgeS001G015082E0LogH4_exact hBridge32
theorem q11EdgeS001G015082E0LogH2_exact : hsum (q11EdgeS001G015082E0LogY ^ 2) 2 4 = q11EdgeS001G015082E0LogH2 := by
  have hBridge1 : q11EdgeS001G015082E0LogY = N3.frac (-152696091091) (946815536685) := rfl
  have hInt2 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152696091091 : Int) * (-152696091091 : Int) * (896459660508104580789225 : Int) = (23316096234470969570281 : Int) * 946815536685 * 946815536685 := rfl
  have hBridge6 : (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) = N3.frac (23316096234470969570281) (896459660508104580789225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E0LogY ^ 2) = (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) := pow_two q11EdgeS001G015082E0LogY
  have hBridge8 : (q11EdgeS001G015082E0LogY ^ 2) = N3.frac (23316096234470969570281) (896459660508104580789225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082E0LogH2 = N3.frac (3768335797544468720477044441818052337164891213416915019594832589142431904) (18491056493399336975693985575778813532766439118091194856955419935737984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082E0LogH3 = N3.frac (3007557446984967582281484035197339225648503002509) (20626758021569857073215597127213847923046153249375) := rfl
  have hInt19 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20626758021569857073215597127213847923046153249375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18491056493399336975693985575778813532766439118091194856955419935737984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23316096234470969570281 : Int) * (3007557446984967582281484035197339225648503002509 : Int) * (18491056493399336975693985575778813532766439118091194856955419935737984375 : Int) = (70124498864601325338247326662289630611603389798676048203748601994835029 : Int) * 896459660508104580789225 * 20626758021569857073215597127213847923046153249375 := rfl
  have hBridge23 : ((q11EdgeS001G015082E0LogY ^ 2) * q11EdgeS001G015082E0LogH3) = N3.frac (70124498864601325338247326662289630611603389798676048203748601994835029) (18491056493399336975693985575778813532766439118091194856955419935737984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18491056493399336975693985575778813532766439118091194856955419935737984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18491056493399336975693985575778813532766439118091194856955419935737984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18491056493399336975693985575778813532766439118091194856955419935737984375 + (70124498864601325338247326662289630611603389798676048203748601994835029 : Int) * 5) * (18491056493399336975693985575778813532766439118091194856955419935737984375 : Int) = (3768335797544468720477044441818052337164891213416915019594832589142431904 : Int) * 5 * 18491056493399336975693985575778813532766439118091194856955419935737984375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082E0LogY ^ 2) * q11EdgeS001G015082E0LogH3)) = N3.frac (3768335797544468720477044441818052337164891213416915019594832589142431904) (18491056493399336975693985575778813532766439118091194856955419935737984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18491056493399336975693985575778813532766439118091194856955419935737984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18491056493399336975693985575778813532766439118091194856955419935737984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3768335797544468720477044441818052337164891213416915019594832589142431904 : Int) * 18491056493399336975693985575778813532766439118091194856955419935737984375 = (3768335797544468720477044441818052337164891213416915019594832589142431904 : Int) * 18491056493399336975693985575778813532766439118091194856955419935737984375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082E0LogY ^ 2) * q11EdgeS001G015082E0LogH3)) = q11EdgeS001G015082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082E0LogY ^ 2) 2 3 q11EdgeS001G015082E0LogH3 q11EdgeS001G015082E0LogH2 q11EdgeS001G015082E0LogH3_exact hBridge32
theorem q11EdgeS001G015082E0LogH1_exact : hsum (q11EdgeS001G015082E0LogY ^ 2) 1 5 = q11EdgeS001G015082E0LogH1 := by
  have hBridge1 : q11EdgeS001G015082E0LogY = N3.frac (-152696091091) (946815536685) := rfl
  have hInt2 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152696091091 : Int) * (-152696091091 : Int) * (896459660508104580789225 : Int) = (23316096234470969570281 : Int) * 946815536685 * 946815536685 := rfl
  have hBridge6 : (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) = N3.frac (23316096234470969570281) (896459660508104580789225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E0LogY ^ 2) = (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) := pow_two q11EdgeS001G015082E0LogY
  have hBridge8 : (q11EdgeS001G015082E0LogY ^ 2) = N3.frac (23316096234470969570281) (896459660508104580789225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082E0LogH1 = N3.frac (5613358288935666204200491482649640671383352825948250834784527612204677034822435508545712924098149) (16576486226508952377384605520624133888936438860223374287050894268215912308050229339688748218359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082E0LogH2 = N3.frac (3768335797544468720477044441818052337164891213416915019594832589142431904) (18491056493399336975693985575778813532766439118091194856955419935737984375) := rfl
  have hInt19 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18491056493399336975693985575778813532766439118091194856955419935737984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16576486226508952377384605520624133888936438860223374287050894268215912308050229339688748218359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23316096234470969570281 : Int) * (3768335797544468720477044441818052337164891213416915019594832589142431904 : Int) * (16576486226508952377384605520624133888936438860223374287050894268215912308050229339688748218359375 : Int) = (87862880099348745072289642441596041737873205873792739100896189466039598805692395316130184645024 : Int) * 896459660508104580789225 * 18491056493399336975693985575778813532766439118091194856955419935737984375 := rfl
  have hBridge23 : ((q11EdgeS001G015082E0LogY ^ 2) * q11EdgeS001G015082E0LogH2) = N3.frac (87862880099348745072289642441596041737873205873792739100896189466039598805692395316130184645024) (16576486226508952377384605520624133888936438860223374287050894268215912308050229339688748218359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16576486226508952377384605520624133888936438860223374287050894268215912308050229339688748218359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16576486226508952377384605520624133888936438860223374287050894268215912308050229339688748218359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16576486226508952377384605520624133888936438860223374287050894268215912308050229339688748218359375 + (87862880099348745072289642441596041737873205873792739100896189466039598805692395316130184645024 : Int) * 3) * (16576486226508952377384605520624133888936438860223374287050894268215912308050229339688748218359375 : Int) = (5613358288935666204200491482649640671383352825948250834784527612204677034822435508545712924098149 : Int) * 3 * 16576486226508952377384605520624133888936438860223374287050894268215912308050229339688748218359375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082E0LogY ^ 2) * q11EdgeS001G015082E0LogH2)) = N3.frac (5613358288935666204200491482649640671383352825948250834784527612204677034822435508545712924098149) (16576486226508952377384605520624133888936438860223374287050894268215912308050229339688748218359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16576486226508952377384605520624133888936438860223374287050894268215912308050229339688748218359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16576486226508952377384605520624133888936438860223374287050894268215912308050229339688748218359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5613358288935666204200491482649640671383352825948250834784527612204677034822435508545712924098149 : Int) * 16576486226508952377384605520624133888936438860223374287050894268215912308050229339688748218359375 = (5613358288935666204200491482649640671383352825948250834784527612204677034822435508545712924098149 : Int) * 16576486226508952377384605520624133888936438860223374287050894268215912308050229339688748218359375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082E0LogY ^ 2) * q11EdgeS001G015082E0LogH2)) = q11EdgeS001G015082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082E0LogY ^ 2) 1 4 q11EdgeS001G015082E0LogH2 q11EdgeS001G015082E0LogH1 q11EdgeS001G015082E0LogH2_exact hBridge32
theorem q11EdgeS001G015082E0LogH0_exact : hsum (q11EdgeS001G015082E0LogY ^ 2) 0 6 = q11EdgeS001G015082E0LogH0 := by
  have hBridge1 : q11EdgeS001G015082E0LogY = N3.frac (-152696091091) (946815536685) := rfl
  have hInt2 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152696091091 : Int) * (-152696091091 : Int) * (896459660508104580789225 : Int) = (23316096234470969570281 : Int) * 946815536685 * 946815536685 := rfl
  have hBridge6 : (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) = N3.frac (23316096234470969570281) (896459660508104580789225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E0LogY ^ 2) = (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) := pow_two q11EdgeS001G015082E0LogY
  have hBridge8 : (q11EdgeS001G015082E0LogY ^ 2) = N3.frac (23316096234470969570281) (896459660508104580789225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082E0LogH0 = N3.frac (14991032817096876311858302084908971603504457047992697366469785071287768747884076649384414806174229655007968995276175244244) (14860151215033487020265088610320368480434209921763031619687724336145372196738519358210795522523222065143590836072177734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082E0LogH1 = N3.frac (5613358288935666204200491482649640671383352825948250834784527612204677034822435508545712924098149) (16576486226508952377384605520624133888936438860223374287050894268215912308050229339688748218359375) := rfl
  have hInt19 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16576486226508952377384605520624133888936438860223374287050894268215912308050229339688748218359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14860151215033487020265088610320368480434209921763031619687724336145372196738519358210795522523222065143590836072177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23316096234470969570281 : Int) * (5613358288935666204200491482649640671383352825948250834784527612204677034822435508545712924098149 : Int) * (14860151215033487020265088610320368480434209921763031619687724336145372196738519358210795522523222065143590836072177734375 : Int) = (130881602063389291593213474588603123070247126229665746782060735142396551145557291173619283651007589864378159203997509869 : Int) * 896459660508104580789225 * 16576486226508952377384605520624133888936438860223374287050894268215912308050229339688748218359375 := rfl
  have hBridge23 : ((q11EdgeS001G015082E0LogY ^ 2) * q11EdgeS001G015082E0LogH1) = N3.frac (130881602063389291593213474588603123070247126229665746782060735142396551145557291173619283651007589864378159203997509869) (14860151215033487020265088610320368480434209921763031619687724336145372196738519358210795522523222065143590836072177734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14860151215033487020265088610320368480434209921763031619687724336145372196738519358210795522523222065143590836072177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14860151215033487020265088610320368480434209921763031619687724336145372196738519358210795522523222065143590836072177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14860151215033487020265088610320368480434209921763031619687724336145372196738519358210795522523222065143590836072177734375 + (130881602063389291593213474588603123070247126229665746782060735142396551145557291173619283651007589864378159203997509869 : Int) * 1) * (14860151215033487020265088610320368480434209921763031619687724336145372196738519358210795522523222065143590836072177734375 : Int) = (14991032817096876311858302084908971603504457047992697366469785071287768747884076649384414806174229655007968995276175244244 : Int) * 1 * 14860151215033487020265088610320368480434209921763031619687724336145372196738519358210795522523222065143590836072177734375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082E0LogY ^ 2) * q11EdgeS001G015082E0LogH1)) = N3.frac (14991032817096876311858302084908971603504457047992697366469785071287768747884076649384414806174229655007968995276175244244) (14860151215033487020265088610320368480434209921763031619687724336145372196738519358210795522523222065143590836072177734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14860151215033487020265088610320368480434209921763031619687724336145372196738519358210795522523222065143590836072177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14860151215033487020265088610320368480434209921763031619687724336145372196738519358210795522523222065143590836072177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14991032817096876311858302084908971603504457047992697366469785071287768747884076649384414806174229655007968995276175244244 : Int) * 14860151215033487020265088610320368480434209921763031619687724336145372196738519358210795522523222065143590836072177734375 = (14991032817096876311858302084908971603504457047992697366469785071287768747884076649384414806174229655007968995276175244244 : Int) * 14860151215033487020265088610320368480434209921763031619687724336145372196738519358210795522523222065143590836072177734375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082E0LogY ^ 2) * q11EdgeS001G015082E0LogH1)) = q11EdgeS001G015082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082E0LogY ^ 2) 0 5 q11EdgeS001G015082E0LogH1 q11EdgeS001G015082E0LogH0 q11EdgeS001G015082E0LogH1_exact hBridge32
theorem q11EdgeS001G015082E0LogP0_exact : (q11EdgeS001G015082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G015082E0LogP0 := by
  have hBridge1 : q11EdgeS001G015082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G015082E0LogP1_exact : (q11EdgeS001G015082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G015082E0LogP1 := by
  have hBridge1 : q11EdgeS001G015082E0LogP1 = N3.frac (23316096234470969570281) (896459660508104580789225) := rfl
  have hBridge2 : q11EdgeS001G015082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082E0LogY = N3.frac (-152696091091) (946815536685) := rfl
  have hInt4 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152696091091 : Int) * (-152696091091 : Int) * (896459660508104580789225 : Int) = (23316096234470969570281 : Int) * 946815536685 * 946815536685 := rfl
  have hBridge8 : (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) = N3.frac (23316096234470969570281) (896459660508104580789225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082E0LogY ^ 2) = (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) := pow_two q11EdgeS001G015082E0LogY
  have hBridge10 : (q11EdgeS001G015082E0LogY ^ 2) = N3.frac (23316096234470969570281) (896459660508104580789225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23316096234470969570281 : Int) * (896459660508104580789225 : Int) = (23316096234470969570281 : Int) * 1 * 896459660508104580789225 := rfl
  have hBridge15 : (q11EdgeS001G015082E0LogP0 * (q11EdgeS001G015082E0LogY ^ 2)) = N3.frac (23316096234470969570281) (896459660508104580789225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23316096234470969570281 : Int) * 896459660508104580789225 = (23316096234470969570281 : Int) * 896459660508104580789225 := rfl
  have hBridge19 : (q11EdgeS001G015082E0LogP0 * (q11EdgeS001G015082E0LogY ^ 2)) = q11EdgeS001G015082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082E0LogY ^ 2) 0 q11EdgeS001G015082E0LogP0 q11EdgeS001G015082E0LogP1 q11EdgeS001G015082E0LogP0_exact hBridge19
theorem q11EdgeS001G015082E0LogP2_exact : (q11EdgeS001G015082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G015082E0LogP2 := by
  have hBridge1 : q11EdgeS001G015082E0LogP2 = N3.frac (543640343615111326404136657179638669798418961) (803639922918306119735672615345994074923876100625) := rfl
  have hBridge2 : q11EdgeS001G015082E0LogP1 = N3.frac (23316096234470969570281) (896459660508104580789225) := rfl
  have hBridge3 : q11EdgeS001G015082E0LogY = N3.frac (-152696091091) (946815536685) := rfl
  have hInt4 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152696091091 : Int) * (-152696091091 : Int) * (896459660508104580789225 : Int) = (23316096234470969570281 : Int) * 946815536685 * 946815536685 := rfl
  have hBridge8 : (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) = N3.frac (23316096234470969570281) (896459660508104580789225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082E0LogY ^ 2) = (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) := pow_two q11EdgeS001G015082E0LogY
  have hBridge10 : (q11EdgeS001G015082E0LogY ^ 2) = N3.frac (23316096234470969570281) (896459660508104580789225) := hBridge9.trans hBridge8
  have hInt11 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (803639922918306119735672615345994074923876100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23316096234470969570281 : Int) * (23316096234470969570281 : Int) * (803639922918306119735672615345994074923876100625 : Int) = (543640343615111326404136657179638669798418961 : Int) * 896459660508104580789225 * 896459660508104580789225 := rfl
  have hBridge15 : (q11EdgeS001G015082E0LogP1 * (q11EdgeS001G015082E0LogY ^ 2)) = N3.frac (543640343615111326404136657179638669798418961) (803639922918306119735672615345994074923876100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (803639922918306119735672615345994074923876100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (803639922918306119735672615345994074923876100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (543640343615111326404136657179638669798418961 : Int) * 803639922918306119735672615345994074923876100625 = (543640343615111326404136657179638669798418961 : Int) * 803639922918306119735672615345994074923876100625 := rfl
  have hBridge19 : (q11EdgeS001G015082E0LogP1 * (q11EdgeS001G015082E0LogY ^ 2)) = q11EdgeS001G015082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082E0LogY ^ 2) 1 q11EdgeS001G015082E0LogP1 q11EdgeS001G015082E0LogP2 q11EdgeS001G015082E0LogP1_exact hBridge19
theorem q11EdgeS001G015082E0LogP3_exact : (q11EdgeS001G015082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G015082E0LogP3 := by
  have hBridge1 : q11EdgeS001G015082E0LogP3 = N3.frac (12675570568670801202082059637942054420740380113464104704955372498041) (720430772470104038014051386069304423354536589016540059361899478015765625) := rfl
  have hBridge2 : q11EdgeS001G015082E0LogP2 = N3.frac (543640343615111326404136657179638669798418961) (803639922918306119735672615345994074923876100625) := rfl
  have hBridge3 : q11EdgeS001G015082E0LogY = N3.frac (-152696091091) (946815536685) := rfl
  have hInt4 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152696091091 : Int) * (-152696091091 : Int) * (896459660508104580789225 : Int) = (23316096234470969570281 : Int) * 946815536685 * 946815536685 := rfl
  have hBridge8 : (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) = N3.frac (23316096234470969570281) (896459660508104580789225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082E0LogY ^ 2) = (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) := pow_two q11EdgeS001G015082E0LogY
  have hBridge10 : (q11EdgeS001G015082E0LogY ^ 2) = N3.frac (23316096234470969570281) (896459660508104580789225) := hBridge9.trans hBridge8
  have hInt11 : (803639922918306119735672615345994074923876100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (720430772470104038014051386069304423354536589016540059361899478015765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (543640343615111326404136657179638669798418961 : Int) * (23316096234470969570281 : Int) * (720430772470104038014051386069304423354536589016540059361899478015765625 : Int) = (12675570568670801202082059637942054420740380113464104704955372498041 : Int) * 803639922918306119735672615345994074923876100625 * 896459660508104580789225 := rfl
  have hBridge15 : (q11EdgeS001G015082E0LogP2 * (q11EdgeS001G015082E0LogY ^ 2)) = N3.frac (12675570568670801202082059637942054420740380113464104704955372498041) (720430772470104038014051386069304423354536589016540059361899478015765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (720430772470104038014051386069304423354536589016540059361899478015765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (720430772470104038014051386069304423354536589016540059361899478015765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12675570568670801202082059637942054420740380113464104704955372498041 : Int) * 720430772470104038014051386069304423354536589016540059361899478015765625 = (12675570568670801202082059637942054420740380113464104704955372498041 : Int) * 720430772470104038014051386069304423354536589016540059361899478015765625 := rfl
  have hBridge19 : (q11EdgeS001G015082E0LogP2 * (q11EdgeS001G015082E0LogY ^ 2)) = q11EdgeS001G015082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082E0LogY ^ 2) 2 q11EdgeS001G015082E0LogP2 q11EdgeS001G015082E0LogP3 q11EdgeS001G015082E0LogP2_exact hBridge19
theorem q11EdgeS001G015082E0LogP4_exact : (q11EdgeS001G015082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G015082E0LogP4 := by
  have hBridge1 : q11EdgeS001G015082E0LogP4 = N3.frac (295544823205956314317421561726680704459828812068983317601294429254852154554278655284319521) (645837125708141001716283331972368852815705410138573024170814062398022557456502441806055125390625) := rfl
  have hBridge2 : q11EdgeS001G015082E0LogP3 = N3.frac (12675570568670801202082059637942054420740380113464104704955372498041) (720430772470104038014051386069304423354536589016540059361899478015765625) := rfl
  have hBridge3 : q11EdgeS001G015082E0LogY = N3.frac (-152696091091) (946815536685) := rfl
  have hInt4 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152696091091 : Int) * (-152696091091 : Int) * (896459660508104580789225 : Int) = (23316096234470969570281 : Int) * 946815536685 * 946815536685 := rfl
  have hBridge8 : (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) = N3.frac (23316096234470969570281) (896459660508104580789225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082E0LogY ^ 2) = (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) := pow_two q11EdgeS001G015082E0LogY
  have hBridge10 : (q11EdgeS001G015082E0LogY ^ 2) = N3.frac (23316096234470969570281) (896459660508104580789225) := hBridge9.trans hBridge8
  have hInt11 : (720430772470104038014051386069304423354536589016540059361899478015765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (645837125708141001716283331972368852815705410138573024170814062398022557456502441806055125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12675570568670801202082059637942054420740380113464104704955372498041 : Int) * (23316096234470969570281 : Int) * (645837125708141001716283331972368852815705410138573024170814062398022557456502441806055125390625 : Int) = (295544823205956314317421561726680704459828812068983317601294429254852154554278655284319521 : Int) * 720430772470104038014051386069304423354536589016540059361899478015765625 * 896459660508104580789225 := rfl
  have hBridge15 : (q11EdgeS001G015082E0LogP3 * (q11EdgeS001G015082E0LogY ^ 2)) = N3.frac (295544823205956314317421561726680704459828812068983317601294429254852154554278655284319521) (645837125708141001716283331972368852815705410138573024170814062398022557456502441806055125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (645837125708141001716283331972368852815705410138573024170814062398022557456502441806055125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (645837125708141001716283331972368852815705410138573024170814062398022557456502441806055125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (295544823205956314317421561726680704459828812068983317601294429254852154554278655284319521 : Int) * 645837125708141001716283331972368852815705410138573024170814062398022557456502441806055125390625 = (295544823205956314317421561726680704459828812068983317601294429254852154554278655284319521 : Int) * 645837125708141001716283331972368852815705410138573024170814062398022557456502441806055125390625 := rfl
  have hBridge19 : (q11EdgeS001G015082E0LogP3 * (q11EdgeS001G015082E0LogY ^ 2)) = q11EdgeS001G015082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082E0LogY ^ 2) 3 q11EdgeS001G015082E0LogP3 q11EdgeS001G015082E0LogP4 q11EdgeS001G015082E0LogP3_exact hBridge19
theorem q11EdgeS001G015082E0LogP5_exact : (q11EdgeS001G015082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G015082E0LogP5 := by
  have hBridge1 : q11EdgeS001G015082E0LogP5 = N3.frac (6890951539469786445009036518079593111334620297118255615579318735093477128065319377325922198209970408682869755401) (578966930455850143646691764038455914822112074873884348819002246862806708963838416553667358020385275265334707898916015625) := rfl
  have hBridge2 : q11EdgeS001G015082E0LogP4 = N3.frac (295544823205956314317421561726680704459828812068983317601294429254852154554278655284319521) (645837125708141001716283331972368852815705410138573024170814062398022557456502441806055125390625) := rfl
  have hBridge3 : q11EdgeS001G015082E0LogY = N3.frac (-152696091091) (946815536685) := rfl
  have hInt4 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152696091091 : Int) * (-152696091091 : Int) * (896459660508104580789225 : Int) = (23316096234470969570281 : Int) * 946815536685 * 946815536685 := rfl
  have hBridge8 : (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) = N3.frac (23316096234470969570281) (896459660508104580789225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082E0LogY ^ 2) = (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) := pow_two q11EdgeS001G015082E0LogY
  have hBridge10 : (q11EdgeS001G015082E0LogY ^ 2) = N3.frac (23316096234470969570281) (896459660508104580789225) := hBridge9.trans hBridge8
  have hInt11 : (645837125708141001716283331972368852815705410138573024170814062398022557456502441806055125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (578966930455850143646691764038455914822112074873884348819002246862806708963838416553667358020385275265334707898916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (295544823205956314317421561726680704459828812068983317601294429254852154554278655284319521 : Int) * (23316096234470969570281 : Int) * (578966930455850143646691764038455914822112074873884348819002246862806708963838416553667358020385275265334707898916015625 : Int) = (6890951539469786445009036518079593111334620297118255615579318735093477128065319377325922198209970408682869755401 : Int) * 645837125708141001716283331972368852815705410138573024170814062398022557456502441806055125390625 * 896459660508104580789225 := rfl
  have hBridge15 : (q11EdgeS001G015082E0LogP4 * (q11EdgeS001G015082E0LogY ^ 2)) = N3.frac (6890951539469786445009036518079593111334620297118255615579318735093477128065319377325922198209970408682869755401) (578966930455850143646691764038455914822112074873884348819002246862806708963838416553667358020385275265334707898916015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (578966930455850143646691764038455914822112074873884348819002246862806708963838416553667358020385275265334707898916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (578966930455850143646691764038455914822112074873884348819002246862806708963838416553667358020385275265334707898916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6890951539469786445009036518079593111334620297118255615579318735093477128065319377325922198209970408682869755401 : Int) * 578966930455850143646691764038455914822112074873884348819002246862806708963838416553667358020385275265334707898916015625 = (6890951539469786445009036518079593111334620297118255615579318735093477128065319377325922198209970408682869755401 : Int) * 578966930455850143646691764038455914822112074873884348819002246862806708963838416553667358020385275265334707898916015625 := rfl
  have hBridge19 : (q11EdgeS001G015082E0LogP4 * (q11EdgeS001G015082E0LogY ^ 2)) = q11EdgeS001G015082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082E0LogY ^ 2) 4 q11EdgeS001G015082E0LogP4 q11EdgeS001G015082E0LogP5 q11EdgeS001G015082E0LogP4_exact hBridge19
theorem q11EdgeS001G015082E0LogP6_exact : (q11EdgeS001G015082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G015082E0LogP6 := by
  have hBridge1 : q11EdgeS001G015082E0LogP6 = N3.frac (160670089241353418572630725187752818421523265478459514722790390677508372577186636237047185028298704659715089075004854379741100548837681) (519020497921870814274558580384274733102198605045792306113809118079461776821401307958190990236904431644593974389777414923427376915936054931640625) := rfl
  have hBridge2 : q11EdgeS001G015082E0LogP5 = N3.frac (6890951539469786445009036518079593111334620297118255615579318735093477128065319377325922198209970408682869755401) (578966930455850143646691764038455914822112074873884348819002246862806708963838416553667358020385275265334707898916015625) := rfl
  have hBridge3 : q11EdgeS001G015082E0LogY = N3.frac (-152696091091) (946815536685) := rfl
  have hInt4 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152696091091 : Int) * (-152696091091 : Int) * (896459660508104580789225 : Int) = (23316096234470969570281 : Int) * 946815536685 * 946815536685 := rfl
  have hBridge8 : (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) = N3.frac (23316096234470969570281) (896459660508104580789225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082E0LogY ^ 2) = (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) := pow_two q11EdgeS001G015082E0LogY
  have hBridge10 : (q11EdgeS001G015082E0LogY ^ 2) = N3.frac (23316096234470969570281) (896459660508104580789225) := hBridge9.trans hBridge8
  have hInt11 : (578966930455850143646691764038455914822112074873884348819002246862806708963838416553667358020385275265334707898916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (519020497921870814274558580384274733102198605045792306113809118079461776821401307958190990236904431644593974389777414923427376915936054931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6890951539469786445009036518079593111334620297118255615579318735093477128065319377325922198209970408682869755401 : Int) * (23316096234470969570281 : Int) * (519020497921870814274558580384274733102198605045792306113809118079461776821401307958190990236904431644593974389777414923427376915936054931640625 : Int) = (160670089241353418572630725187752818421523265478459514722790390677508372577186636237047185028298704659715089075004854379741100548837681 : Int) * 578966930455850143646691764038455914822112074873884348819002246862806708963838416553667358020385275265334707898916015625 * 896459660508104580789225 := rfl
  have hBridge15 : (q11EdgeS001G015082E0LogP5 * (q11EdgeS001G015082E0LogY ^ 2)) = N3.frac (160670089241353418572630725187752818421523265478459514722790390677508372577186636237047185028298704659715089075004854379741100548837681) (519020497921870814274558580384274733102198605045792306113809118079461776821401307958190990236904431644593974389777414923427376915936054931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (519020497921870814274558580384274733102198605045792306113809118079461776821401307958190990236904431644593974389777414923427376915936054931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (519020497921870814274558580384274733102198605045792306113809118079461776821401307958190990236904431644593974389777414923427376915936054931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (160670089241353418572630725187752818421523265478459514722790390677508372577186636237047185028298704659715089075004854379741100548837681 : Int) * 519020497921870814274558580384274733102198605045792306113809118079461776821401307958190990236904431644593974389777414923427376915936054931640625 = (160670089241353418572630725187752818421523265478459514722790390677508372577186636237047185028298704659715089075004854379741100548837681 : Int) * 519020497921870814274558580384274733102198605045792306113809118079461776821401307958190990236904431644593974389777414923427376915936054931640625 := rfl
  have hBridge19 : (q11EdgeS001G015082E0LogP5 * (q11EdgeS001G015082E0LogY ^ 2)) = q11EdgeS001G015082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082E0LogY ^ 2) 5 q11EdgeS001G015082E0LogP5 q11EdgeS001G015082E0LogP6 q11EdgeS001G015082E0LogP5_exact hBridge19
def q11EdgeS001G015082E0LogPositive : QI := ⟨((964301407091 : Rat) / 549755813888), ((964301407205 : Rat) / 549755813888)⟩
theorem q11EdgeS001G015082E0LogPositive_exact : logPos q11EdgeS001G015082E0LogArgument q11EdgeS001G015082E0LogK = q11EdgeS001G015082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G015082E0LogArgument q11EdgeS001G015082E0LogK q11EdgeS001G015082E0LogDown q11EdgeS001G015082E0LogUp q11EdgeS001G015082E0LogY q11EdgeS001G015082E0LogH0 q11EdgeS001G015082E0LogP6 q11EdgeS001G015082E0LogPositive
    q11EdgeS001G015082E0LogDown_exact q11EdgeS001G015082E0LogUp_exact q11EdgeS001G015082E0LogY_exact q11EdgeS001G015082E0LogH0_exact q11EdgeS001G015082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082E0LogDown = N3.frac (397059722797) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G015082E0LogUp = N3.frac (794119445595) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G015082E0LogY = N3.frac (-152696091091) (946815536685) := rfl
  have hBridge7 : q11EdgeS001G015082E0LogH0 = N3.frac (14991032817096876311858302084908971603504457047992697366469785071287768747884076649384414806174229655007968995276175244244) (14860151215033487020265088610320368480434209921763031619687724336145372196738519358210795522523222065143590836072177734375) := rfl
  have hBridge8 : q11EdgeS001G015082E0LogP6 = N3.frac (160670089241353418572630725187752818421523265478459514722790390677508372577186636237047185028298704659715089075004854379741100548837681) (519020497921870814274558580384274733102198605045792306113809118079461776821401307958190990236904431644593974389777414923427376915936054931640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (397059722797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397059722796 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G015082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (946815536685 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946815536684 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-152696091091 : Int) * 1 < (0 : Int) * 946815536685 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152696091090 rfl
  have hBridge16 : q11EdgeS001G015082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G015082E0LogY) = N3.frac (152696091091) (946815536685) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-152696091091) (946815536685))
  have hInt18 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (14860151215033487020265088610320368480434209921763031619687724336145372196738519358210795522523222065143590836072177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14069822047882185853339271343549560512589274388908016644387257529433815920634058612756616124018619504984362989043726818968972998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-152696091091 : Int) * (14991032817096876311858302084908971603504457047992697366469785071287768747884076649384414806174229655007968995276175244244 : Int) * (14069822047882185853339271343549560512589274388908016644387257529433815920634058612756616124018619504984362989043726818968972998046875 : Int) = (-2289072112587594967487075418641855544411848908224789875773266110344549065401049981562828672319309280617850338033594603797160997430204 : Int) * 946815536685 * 14860151215033487020265088610320368480434209921763031619687724336145372196738519358210795522523222065143590836072177734375 := rfl
  have hBridge22 : (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogH0) = N3.frac (-2289072112587594967487075418641855544411848908224789875773266110344549065401049981562828672319309280617850338033594603797160997430204) (14069822047882185853339271343549560512589274388908016644387257529433815920634058612756616124018619504984362989043726818968972998046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14069822047882185853339271343549560512589274388908016644387257529433815920634058612756616124018619504984362989043726818968972998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14069822047882185853339271343549560512589274388908016644387257529433815920634058612756616124018619504984362989043726818968972998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2289072112587594967487075418641855544411848908224789875773266110344549065401049981562828672319309280617850338033594603797160997430204 : Int) * (14069822047882185853339271343549560512589274388908016644387257529433815920634058612756616124018619504984362989043726818968972998046875 : Int) = (-4578144225175189934974150837283711088823697816449579751546532220689098130802099963125657344638618561235700676067189207594321994860408 : Int) * 1 * 14069822047882185853339271343549560512589274388908016644387257529433815920634058612756616124018619504984362989043726818968972998046875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogH0)) = N3.frac (-4578144225175189934974150837283711088823697816449579751546532220689098130802099963125657344638618561235700676067189207594321994860408) (14069822047882185853339271343549560512589274388908016644387257529433815920634058612756616124018619504984362989043726818968972998046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (519020497921870814274558580384274733102198605045792306113809118079461776821401307958190990236904431644593974389777414923427376915936054931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (491416671290412042216604141228008794956643307189890191314189986824052138697098772788195563962886264740631141040774248488416820054283775979242959346923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152696091091 : Int) * (160670089241353418572630725187752818421523265478459514722790390677508372577186636237047185028298704659715089075004854379741100548837681 : Int) * (491416671290412042216604141228008794956643307189890191314189986824052138697098772788195563962886264740631141040774248488416820054283775979242959346923828125 : Int) = (24533694582396800686490672412774492439284899380474629758466857108592295663961257035360038433946230419477161399504120175636137394401908632149199971 : Int) * 946815536685 * 519020497921870814274558580384274733102198605045792306113809118079461776821401307958190990236904431644593974389777414923427376915936054931640625 := rfl
  have hBridge32 : ((-q11EdgeS001G015082E0LogY) * q11EdgeS001G015082E0LogP6) = N3.frac (24533694582396800686490672412774492439284899380474629758466857108592295663961257035360038433946230419477161399504120175636137394401908632149199971) (491416671290412042216604141228008794956643307189890191314189986824052138697098772788195563962886264740631141040774248488416820054283775979242959346923828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (946815536685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-152696091091 : Int) * (-152696091091 : Int) * (896459660508104580789225 : Int) = (23316096234470969570281 : Int) * 946815536685 * 946815536685 := rfl
  have hBridge37 : (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) = N3.frac (23316096234470969570281) (896459660508104580789225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G015082E0LogY ^ 2) = (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogY) := pow_two q11EdgeS001G015082E0LogY
  have hBridge39 : (q11EdgeS001G015082E0LogY ^ 2) = N3.frac (23316096234470969570281) (896459660508104580789225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 896459660508104580789225 - (23316096234470969570281 : Int) * 1) * (896459660508104580789225 : Int) = (873143564273633611218944 : Int) * 1 * 896459660508104580789225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G015082E0LogY ^ 2)) = N3.frac (873143564273633611218944) (896459660508104580789225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (491416671290412042216604141228008794956643307189890191314189986824052138697098772788195563962886264740631141040774248488416820054283775979242959346923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (896459660508104580789225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (478635372918841816529803372135472345529103914298831044499740610460748385379883141246387737447806375325041001749261128260378051905699736868775526400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (873143564273633611218944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (24533694582396800686490672412774492439284899380474629758466857108592295663961257035360038433946230419477161399504120175636137394401908632149199971 : Int) * 896459660508104580789225 * (478635372918841816529803372135472345529103914298831044499740610460748385379883141246387737447806375325041001749261128260378051905699736868775526400000000000 : Int) = (24533694582396800686490672412774492439284899380474629758466857108592295663961257035360038433946230419477161399504120175636137394401908632149199971 : Int) * 491416671290412042216604141228008794956643307189890191314189986824052138697098772788195563962886264740631141040774248488416820054283775979242959346923828125 * (873143564273633611218944 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G015082E0LogY) * q11EdgeS001G015082E0LogP6) / ((1 : Rat) - (q11EdgeS001G015082E0LogY ^ 2))) = N3.frac (24533694582396800686490672412774492439284899380474629758466857108592295663961257035360038433946230419477161399504120175636137394401908632149199971) (478635372918841816529803372135472345529103914298831044499740610460748385379883141246387737447806375325041001749261128260378051905699736868775526400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (478635372918841816529803372135472345529103914298831044499740610460748385379883141246387737447806375325041001749261128260378051905699736868775526400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (239317686459420908264901686067736172764551957149415522249870305230374192689941570623193868723903187662520500874630564130189025952849868434387763200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (24533694582396800686490672412774492439284899380474629758466857108592295663961257035360038433946230419477161399504120175636137394401908632149199971 : Int) * (239317686459420908264901686067736172764551957149415522249870305230374192689941570623193868723903187662520500874630564130189025952849868434387763200000000000 : Int) = (24533694582396800686490672412774492439284899380474629758466857108592295663961257035360038433946230419477161399504120175636137394401908632149199971 : Int) * 1 * 478635372918841816529803372135472345529103914298831044499740610460748385379883141246387737447806375325041001749261128260378051905699736868775526400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G015082E0LogY) * q11EdgeS001G015082E0LogP6) / ((1 : Rat) - (q11EdgeS001G015082E0LogY ^ 2)))) = N3.frac (24533694582396800686490672412774492439284899380474629758466857108592295663961257035360038433946230419477161399504120175636137394401908632149199971) (239317686459420908264901686067736172764551957149415522249870305230374192689941570623193868723903187662520500874630564130189025952849868434387763200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G015082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G015082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G015082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G015082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((794119445595 : Int) * 549755813888 - (397059722797 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G015082E0LogUp - q11EdgeS001G015082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (794119445594 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (397059722797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (794119445594 : Int) = (1 : Int) * 1099511627776 * (397059722797 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G015082E0LogUp - q11EdgeS001G015082E0LogDown) / q11EdgeS001G015082E0LogDown) = N3.frac (1) (794119445594) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14069822047882185853339271343549560512589274388908016644387257529433815920634058612756616124018619504984362989043726818968972998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (239317686459420908264901686067736172764551957149415522249870305230374192689941570623193868723903187662520500874630564130189025952849868434387763200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3685492371475081987279485965443137060574100140100999042648002700547762567425100187597185578348109090002815713469310687604910999673887973889571553280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4578144225175189934974150837283711088823697816449579751546532220689098130802099963125657344638618561235700676067189207594321994860408 : Int) * 239317686459420908264901686067736172764551957149415522249870305230374192689941570623193868723903187662520500874630564130189025952849868434387763200000000000 - (24533694582396800686490672412774492439284899380474629758466857108592295663961257035360038433946230419477161399504120175636137394401908632149199971 : Int) * 14069822047882185853339271343549560512589274388908016644387257529433815920634058612756616124018619504984362989043726818968972998046875) * (3685492371475081987279485965443137060574100140100999042648002700547762567425100187597185578348109090002815713469310687604910999673887973889571553280000000000 : Int) = (-1199213150336284296933740685180178090045559140589273122585380215256252873393889709488729720599719134747555710749634942120314755626133700283395427979899230299 : Int) * 14069822047882185853339271343549560512589274388908016644387257529433815920634058612756616124018619504984362989043726818968972998046875 * 239317686459420908264901686067736172764551957149415522249870305230374192689941570623193868723903187662520500874630564130189025952849868434387763200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082E0LogY) * q11EdgeS001G015082E0LogP6) / ((1 : Rat) - (q11EdgeS001G015082E0LogY ^ 2))))) = N3.frac (-1199213150336284296933740685180178090045559140589273122585380215256252873393889709488729720599719134747555710749634942120314755626133700283395427979899230299) (3685492371475081987279485965443137060574100140100999042648002700547762567425100187597185578348109090002815713469310687604910999673887973889571553280000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G015082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3685492371475081987279485965443137060574100140100999042648002700547762567425100187597185578348109090002815713469310687604910999673887973889571553280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (179955682200931737660131150656403176785844733403369093879297006862683719112553720097518827067778764160293736009243685918208544905951561225076736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1199213150336284296933740685180178090045559140589273122585380215256252873393889709488729720599719134747555710749634942120314755626133700283395427979899230299 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 3685492371475081987279485965443137060574100140100999042648002700547762567425100187597185578348109090002815713469310687604910999673887973889571553280000000000) * (179955682200931737660131150656403176785844733403369093879297006862683719112553720097518827067778764160293736009243685918208544905951561225076736000000000000000000000 : Int) = (315651991623688220762685433858752475710743163650560410449838821972364029145152342669645747395276169957783404356380764408726008184208308350216845489151860452821909361 : Int) * 3685492371475081987279485965443137060574100140100999042648002700547762567425100187597185578348109090002815713469310687604910999673887973889571553280000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082E0LogY) * q11EdgeS001G015082E0LogP6) / ((1 : Rat) - (q11EdgeS001G015082E0LogY ^ 2))))) + ((q11EdgeS001G015082E0LogK : Rat) * L2.lo)) = N3.frac (315651991623688220762685433858752475710743163650560410449838821972364029145152342669645747395276169957783404356380764408726008184208308350216845489151860452821909361) (179955682200931737660131150656403176785844733403369093879297006862683719112553720097518827067778764160293736009243685918208544905951561225076736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14069822047882185853339271343549560512589274388908016644387257529433815920634058612756616124018619504984362989043726818968972998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (239317686459420908264901686067736172764551957149415522249870305230374192689941570623193868723903187662520500874630564130189025952849868434387763200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (18427461857375409936397429827215685302870500700504995213240013502738812837125500937985927891740545450014078567346553438024554998369439869447857766400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4578144225175189934974150837283711088823697816449579751546532220689098130802099963125657344638618561235700676067189207594321994860408 : Int) * 239317686459420908264901686067736172764551957149415522249870305230374192689941570623193868723903187662520500874630564130189025952849868434387763200000000000 + (24533694582396800686490672412774492439284899380474629758466857108592295663961257035360038433946230419477161399504120175636137394401908632149199971 : Int) * 14069822047882185853339271343549560512589274388908016644387257529433815920634058612756616124018619504984362989043726818968972998046875) * (18427461857375409936397429827215685302870500700504995213240013502738812837125500937985927891740545450014078567346553438024554998369439869447857766400000000000 : Int) = (-5996065747903232518979596120181326898660523867296491108333808093477368372246235015193615019553149754910059069148691855077939271082703342679083210548519355961 : Int) * 14069822047882185853339271343549560512589274388908016644387257529433815920634058612756616124018619504984362989043726818968972998046875 * 239317686459420908264901686067736172764551957149415522249870305230374192689941570623193868723903187662520500874630564130189025952849868434387763200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082E0LogY) * q11EdgeS001G015082E0LogP6) / ((1 : Rat) - (q11EdgeS001G015082E0LogY ^ 2))))) = N3.frac (-5996065747903232518979596120181326898660523867296491108333808093477368372246235015193615019553149754910059069148691855077939271082703342679083210548519355961) (18427461857375409936397429827215685302870500700504995213240013502738812837125500937985927891740545450014078567346553438024554998369439869447857766400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (18427461857375409936397429827215685302870500700504995213240013502738812837125500937985927891740545450014078567346553438024554998369439869447857766400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (794119445594 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (18427461857375409936397429827215685302870500700504995213240013502738812837125500937985927891740545450014078567346553438024554998369439869447857766400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5996065747903232518979596120181326898660523867296491108333808093477368372246235015193615019553149754910059069148691855077939271082703342679083210548519355961 : Int) * 794119445594 + (1 : Int) * 18427461857375409936397429827215685302870500700504995213240013502738812837125500937985927891740545450014078567346553438024554998369439869447857766400000000000) * (18427461857375409936397429827215685302870500700504995213240013502738812837125500937985927891740545450014078567346553438024554998369439869447857766400000000000 : Int) = (-5996065747880027619566017726209709865900325975601101439298007651887659469955784584431781772836143625760509148815005244634674395690154279716400944948519355961 : Int) * 18427461857375409936397429827215685302870500700504995213240013502738812837125500937985927891740545450014078567346553438024554998369439869447857766400000000000 * 794119445594 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082E0LogY) * q11EdgeS001G015082E0LogP6) / ((1 : Rat) - (q11EdgeS001G015082E0LogY ^ 2))))) + ((q11EdgeS001G015082E0LogUp - q11EdgeS001G015082E0LogDown) / q11EdgeS001G015082E0LogDown)) = N3.frac (-5996065747880027619566017726209709865900325975601101439298007651887659469955784584431781772836143625760509148815005244634674395690154279716400944948519355961) (18427461857375409936397429827215685302870500700504995213240013502738812837125500937985927891740545450014078567346553438024554998369439869447857766400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G015082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (18427461857375409936397429827215685302870500700504995213240013502738812837125500937985927891740545450014078567346553438024554998369439869447857766400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (179955682200931737660131150656403176785844733403369093879297006862683719112553720097518827067778764160293736009243685918208544905951561225076736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5996065747880027619566017726209709865900325975601101439298007651887659469955784584431781772836143625760509148815005244634674395690154279716400944948519355961 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 18427461857375409936397429827215685302870500700504995213240013502738812837125500937985927891740545450014078567346553438024554998369439869447857766400000000000) * (179955682200931737660131150656403176785844733403369093879297006862683719112553720097518827067778764160293736009243685918208544905951561225076736000000000000000000000 : Int) = (315651991660811207727118715941401956317546503658635715425791018520167934249189295829021560565919026899103982370134583767289891173881686104266160527687847905383858319 : Int) * 18427461857375409936397429827215685302870500700504995213240013502738812837125500937985927891740545450014078567346553438024554998369439869447857766400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082E0LogY) * q11EdgeS001G015082E0LogP6) / ((1 : Rat) - (q11EdgeS001G015082E0LogY ^ 2))))) + ((q11EdgeS001G015082E0LogUp - q11EdgeS001G015082E0LogDown) / q11EdgeS001G015082E0LogDown)) + ((q11EdgeS001G015082E0LogK : Rat) * L2.hi)) = N3.frac (315651991660811207727118715941401956317546503658635715425791018520167934249189295829021560565919026899103982370134583767289891173881686104266160527687847905383858319) (179955682200931737660131150656403176785844733403369093879297006862683719112553720097518827067778764160293736009243685918208544905951561225076736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (179955682200931737660131150656403176785844733403369093879297006862683719112553720097518827067778764160293736009243685918208544905951561225076736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1928602814182 : Int) * 179955682200931737660131150656403176785844733403369093879297006862683719112553720097518827067778764160293736009243685918208544905951561225076736000000000000000000000 ≤ (315651991623688220762685433858752475710743163650560410449838821972364029145152342669645747395276169957783404356380764408726008184208308350216845489151860452821909361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139156017689212563940736146204112012250458332669404680491061050751233883473995785210293908024678713549061259821975055428073672750792307854175084141018014149442011136 rfl
  have hInt115 : (315651991623688220762685433858752475710743163650560410449838821972364029145152342669645747395276169957783404356380764408726008184208308350216845489151860452821909361 : Int) * 1099511627776 < ((1928602814182 : Int)+1) * 179955682200931737660131150656403176785844733403369093879297006862683719112553720097518827067778764160293736009243685918208544905951561225076736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40799664511719173719395004452291164535386400733964413388235956111449835638557934887224919043100050611232476187268630490134872155159253370901651858981985850557988863 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082E0LogY) * q11EdgeS001G015082E0LogP6) / ((1 : Rat) - (q11EdgeS001G015082E0LogY ^ 2))))) + ((q11EdgeS001G015082E0LogK : Rat) * L2.lo))) = N3.frac (1928602814182) 1099511627776 := root129_rdn_cert (1928602814182 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (179955682200931737660131150656403176785844733403369093879297006862683719112553720097518827067778764160293736009243685918208544905951561225076736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1928602814410 : Int)-1) * 179955682200931737660131150656403176785844733403369093879297006862683719112553720097518827067778764160293736009243685918208544905951561225076736000000000000000000000 < (315651991660811207727118715941401956317546503658635715425791018520167934249189295829021560565919026899103982370134583767289891173881686104266160527687847905383858319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106371983248975115135070736027875474056167409001452531729199991911134642045067618450707455537388496110042024795293543653706952026697263160295744062918094439049068543 rfl
  have hInt119 : (315651991660811207727118715941401956317546503658635715425791018520167934249189295829021560565919026899103982370134583767289891173881686104266160527687847905383858319 : Int) * 1099511627776 ≤ (1928602814410 : Int) * 179955682200931737660131150656403176785844733403369093879297006862683719112553720097518827067778764160293736009243685918208544905951561225076736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73583698951956622525060414628527702729677324401916562150097014951549077067486101646811371530390268050251711213950142264501592879254298064780991937081905560950931456 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082E0LogY) * q11EdgeS001G015082E0LogP6) / ((1 : Rat) - (q11EdgeS001G015082E0LogY ^ 2))))) + ((q11EdgeS001G015082E0LogUp - q11EdgeS001G015082E0LogDown) / q11EdgeS001G015082E0LogDown)) + ((q11EdgeS001G015082E0LogK : Rat) * L2.hi))) = N3.frac (1928602814410) 1099511627776 := root129_rup_cert (1928602814410 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G015082E0LogPositive.lo = N3.frac (964301407091) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G015082E0LogPositive.hi = N3.frac (964301407205) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1928602814182 : Int) * 549755813888 = (964301407091 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082E0LogY) * q11EdgeS001G015082E0LogP6) / ((1 : Rat) - (q11EdgeS001G015082E0LogY ^ 2))))) + ((q11EdgeS001G015082E0LogK : Rat) * L2.lo))) = q11EdgeS001G015082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1928602814410 : Int) * 549755813888 = (964301407205 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G015082E0LogY * q11EdgeS001G015082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082E0LogY) * q11EdgeS001G015082E0LogP6) / ((1 : Rat) - (q11EdgeS001G015082E0LogY ^ 2))))) + ((q11EdgeS001G015082E0LogUp - q11EdgeS001G015082E0LogDown) / q11EdgeS001G015082E0LogDown)) + ((q11EdgeS001G015082E0LogK : Rat) * L2.hi))) = q11EdgeS001G015082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G015082E0LogValue : QI := ⟨((964301407091 : Rat) / 549755813888), ((964301407205 : Rat) / 549755813888)⟩
theorem q11EdgeS001G015082E0LogValue_exact : logI q11EdgeS001G015082E0LogArgument = q11EdgeS001G015082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G015082E0LogArgument q11EdgeS001G015082E0LogK q11EdgeS001G015082E0LogPositive q11EdgeS001G015082E0LogValue q11EdgeS001G015082E0LogK_exact q11EdgeS001G015082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082E0LogArgument = N3.frac (144974088275774218415531286700991232398424481) (25090793436335922336315924129178512025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25090793436335922336315924129178512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25090793436335922336315924129178512024999999 rfl
  have hInt7 : (0 : Int) * 25090793436335922336315924129178512025000000 < (144974088275774218415531286700991232398424481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144974088275774218415531286700991232398424480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G015082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082E0LogPositive.lo = N3.frac (964301407091) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G015082E0LogPositive.hi = N3.frac (964301407205) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G015082E0LogValue.lo = N3.frac (964301407091) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G015082E0LogValue.hi = N3.frac (964301407205) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (964301407091 : Int) * 549755813888 = (964301407091 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G015082E0LogPositive.lo = q11EdgeS001G015082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (964301407205 : Int) * 549755813888 = (964301407205 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G015082E0LogPositive.hi = q11EdgeS001G015082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G015082E0AtanMagnitude : Rat := ((12030637518508880015441 : Rat) / 487697830650000000000)
def q11EdgeS001G015082E0AtanReduced : Rat := ((487697830650000000000 : Rat) / 12030637518508880015441)
def q11EdgeS001G015082E0AtanRatio : Rat := ((487697830650000000000 : Rat) / 12030637518508880015441)
def q11EdgeS001G015082E0AtanDown : Rat := ((5571498547 : Rat) / 137438953472)
def q11EdgeS001G015082E0AtanUp : Rat := ((44571988377 : Rat) / 1099511627776)
def q11EdgeS001G015082E0AtanIndex : Nat := 0
theorem q11EdgeS001G015082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G015082E0AtanArgument = q11EdgeS001G015082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G015082E0AtanArgument = N3.frac (12030637518508880015441) (487697830650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt5 : (0 : Int) * 487697830650000000000 ≤ (12030637518508880015441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12030637518508880015441 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G015082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G015082E0AtanMagnitude = N3.frac (12030637518508880015441) (487697830650000000000) := rfl
  have hInt8 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12030637518508880015441 : Int) * 487697830650000000000 = (12030637518508880015441 : Int) * 487697830650000000000 := rfl
  have hBridge11 : q11EdgeS001G015082E0AtanArgument = q11EdgeS001G015082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G015082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G015082E0AtanMagnitude = q11EdgeS001G015082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G015082E0AtanMagnitude = N3.frac (12030637518508880015441) (487697830650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt5 : (1 : Int) * 487697830650000000000 < (12030637518508880015441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11542939687858880015440 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G015082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (487697830650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12030637518508880015441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12030637518508880015441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 487697830650000000000 * (12030637518508880015441 : Int) = (487697830650000000000 : Int) * 1 * (12030637518508880015441 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G015082E0AtanMagnitude) = N3.frac (487697830650000000000) (12030637518508880015441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G015082E0AtanReduced = N3.frac (487697830650000000000) (12030637518508880015441) := rfl
  have hInt14 : (12030637518508880015441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12030637518508880015441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (487697830650000000000 : Int) * 12030637518508880015441 = (487697830650000000000 : Int) * 12030637518508880015441 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G015082E0AtanMagnitude) = q11EdgeS001G015082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G015082E0AtanIndex_exact : atIdx q11EdgeS001G015082E0AtanReduced = q11EdgeS001G015082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G015082E0AtanReduced = N3.frac (487697830650000000000) (12030637518508880015441) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12030637518508880015441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12030637518508880015440 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (487697830650000000000 : Int) * 8 < (1 : Int) * 12030637518508880015441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8129054873308880015440 rfl
  have hBridge13 : q11EdgeS001G015082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G015082E0AtanIndex]
theorem q11EdgeS001G015082E0AtanRatio_exact : (q11EdgeS001G015082E0AtanReduced - (q11EdgeS001G015082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G015082E0AtanReduced * ((q11EdgeS001G015082E0AtanIndex : Rat) / 4)) = q11EdgeS001G015082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G015082E0AtanReduced = N3.frac (487697830650000000000) (12030637518508880015441) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G015082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G015082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G015082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G015082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12030637518508880015441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12030637518508880015441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((487697830650000000000 : Int) * 1 - (0 : Int) * 12030637518508880015441) * (12030637518508880015441 : Int) = (487697830650000000000 : Int) * 12030637518508880015441 * 1 := rfl
  have hBridge16 : (q11EdgeS001G015082E0AtanReduced - ((q11EdgeS001G015082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (487697830650000000000) (12030637518508880015441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12030637518508880015441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (487697830650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12030637518508880015441 * 1 := rfl
  have hBridge22 : (q11EdgeS001G015082E0AtanReduced * ((q11EdgeS001G015082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G015082E0AtanReduced * ((q11EdgeS001G015082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12030637518508880015441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12030637518508880015441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (487697830650000000000 : Int) * 1 * (12030637518508880015441 : Int) = (487697830650000000000 : Int) * 12030637518508880015441 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082E0AtanReduced - ((q11EdgeS001G015082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082E0AtanReduced * ((q11EdgeS001G015082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (487697830650000000000) (12030637518508880015441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G015082E0AtanRatio = N3.frac (487697830650000000000) (12030637518508880015441) := rfl
  have hInt35 : (12030637518508880015441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12030637518508880015441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (487697830650000000000 : Int) * 12030637518508880015441 = (487697830650000000000 : Int) * 12030637518508880015441 := rfl
  have hBridge38 : ((q11EdgeS001G015082E0AtanReduced - ((q11EdgeS001G015082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082E0AtanReduced * ((q11EdgeS001G015082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G015082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G015082E0AtanDown_exact : rdn q11EdgeS001G015082E0AtanRatio = q11EdgeS001G015082E0AtanDown := by
  have hBridge1 : q11EdgeS001G015082E0AtanRatio = N3.frac (487697830650000000000) (12030637518508880015441) := rfl
  have hInt2 : 0 < (12030637518508880015441 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (44571988376 : Int) * 12030637518508880015441 ≤ (487697830650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9958199233385047486184 rfl
  have hInt4 : (487697830650000000000 : Int) * 1099511627776 < ((44571988376 : Int)+1) * 12030637518508880015441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2072438285123832529256 rfl
  have hBridge5 : (rdn q11EdgeS001G015082E0AtanRatio) = N3.frac (44571988376) 1099511627776 := root129_rdn_cert (44571988376 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082E0AtanDown = N3.frac (5571498547) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44571988376 : Int) * 137438953472 = (5571498547 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G015082E0AtanRatio) = q11EdgeS001G015082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G015082E0AtanUp_exact : rup q11EdgeS001G015082E0AtanRatio = q11EdgeS001G015082E0AtanUp := by
  have hBridge1 : q11EdgeS001G015082E0AtanRatio = N3.frac (487697830650000000000) (12030637518508880015441) := rfl
  have hInt2 : 0 < (12030637518508880015441 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((44571988377 : Int)-1) * 12030637518508880015441 < (487697830650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9958199233385047486183 rfl
  have hInt4 : (487697830650000000000 : Int) * 1099511627776 ≤ (44571988377 : Int) * 12030637518508880015441 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2072438285123832529257 rfl
  have hBridge5 : (rup q11EdgeS001G015082E0AtanRatio) = N3.frac (44571988377) 1099511627776 := root129_rup_cert (44571988377 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082E0AtanUp = N3.frac (44571988377) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44571988377 : Int) * 1099511627776 = (44571988377 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G015082E0AtanRatio) = q11EdgeS001G015082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G015082E0AtanH0 : Rat := ((8328444724711288581089048173776243863415127737924621139357592097357767219571523080541837792589579883538221005277997 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS001G015082E0AtanH1 : Rat := ((146903715092981357122372633146445980528962651338716261417394592621348433671923476596698225307 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS001G015082E0AtanH2 : Rat := ((4665335132512566968230096173420159078192883448171402404643295857509597 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G015082E0AtanH3 : Rat := ((35279291443871824072373561675711664285504917935 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G015082E0AtanH4 : Rat := ((207504750881731381401743 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G015082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082E0AtanP1 : Rat := ((31041596059223111209 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G015082E0AtanP2 : Rat := ((963580685903975787533076029273581441681 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G015082E0AtanP3 : Rat := ((29911082422300357310519239498309406033280616082392410902329 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G015082E0AtanP4 : Rat := ((928487738247176442966243945335080331427542760060441414047651934730254404105761 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G015082E0AtanP5 : Rat := ((28821741316610531861680599400572559283322264867603100561198261532288231545325640225773509900575049 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G015082E0AtanP6 : Rat := ((894672851673645410626072655015363497896826700535068767207901796196687192208626893380572397045759283626222659977624241 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G015082E0AtanH6_exact : hsum (-q11EdgeS001G015082E0AtanDown ^ 2) 6 0 = q11EdgeS001G015082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G015082E0AtanDown = N3.frac (5571498547) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5571498547 : Int) * (5571498547 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31041596059223111209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanDown) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E0AtanDown ^ 2) = (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanDown) := pow_two q11EdgeS001G015082E0AtanDown
  have hBridge8 : (q11EdgeS001G015082E0AtanDown ^ 2) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082E0AtanDown ^ 2)) = N3.frac (-31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G015082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G015082E0AtanH5_exact : hsum (-q11EdgeS001G015082E0AtanDown ^ 2) 5 1 = q11EdgeS001G015082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G015082E0AtanDown = N3.frac (5571498547) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5571498547 : Int) * (5571498547 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31041596059223111209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanDown) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E0AtanDown ^ 2) = (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanDown) := pow_two q11EdgeS001G015082E0AtanDown
  have hBridge8 : (q11EdgeS001G015082E0AtanDown ^ 2) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082E0AtanDown ^ 2)) = N3.frac (-31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-31041596059223111209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082E0AtanDown ^ 2)) * q11EdgeS001G015082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082E0AtanDown ^ 2)) * q11EdgeS001G015082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082E0AtanDown ^ 2)) * q11EdgeS001G015082E0AtanH6)) = q11EdgeS001G015082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082E0AtanDown ^ 2) 5 0 q11EdgeS001G015082E0AtanH6 q11EdgeS001G015082E0AtanH5 q11EdgeS001G015082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6fd8d9a61d483947 : q11EdgeS001G015082E0AtanH4 = N3.frac (207504750881731381401743) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G015082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E0AtanH4_exact : hsum (-q11EdgeS001G015082E0AtanDown ^ 2) 4 2 = q11EdgeS001G015082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G015082E0AtanDown = N3.frac (5571498547) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5571498547 : Int) * (5571498547 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31041596059223111209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanDown) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E0AtanDown ^ 2) = (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanDown) := pow_two q11EdgeS001G015082E0AtanDown
  have hBridge8 : (q11EdgeS001G015082E0AtanDown ^ 2) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082E0AtanDown ^ 2)) = N3.frac (-31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082E0AtanH4 = N3.frac (207504750881731381401743) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6fd8d9a61d483947
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-31041596059223111209 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-31041596059223111209 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082E0AtanDown ^ 2)) * q11EdgeS001G015082E0AtanH5) = N3.frac (-31041596059223111209) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-31041596059223111209 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207504750881731381401743 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082E0AtanDown ^ 2)) * q11EdgeS001G015082E0AtanH5)) = N3.frac (207504750881731381401743) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207504750881731381401743 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207504750881731381401743 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082E0AtanDown ^ 2)) * q11EdgeS001G015082E0AtanH5)) = q11EdgeS001G015082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082E0AtanDown ^ 2) 4 1 q11EdgeS001G015082E0AtanH5 q11EdgeS001G015082E0AtanH4 q11EdgeS001G015082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_276cfb3b7ddb6451 : q11EdgeS001G015082E0AtanH3 = N3.frac (35279291443871824072373561675711664285504917935) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G015082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E0AtanH3_exact : hsum (-q11EdgeS001G015082E0AtanDown ^ 2) 3 3 = q11EdgeS001G015082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G015082E0AtanDown = N3.frac (5571498547) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5571498547 : Int) * (5571498547 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31041596059223111209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanDown) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E0AtanDown ^ 2) = (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanDown) := pow_two q11EdgeS001G015082E0AtanDown
  have hBridge8 : (q11EdgeS001G015082E0AtanDown ^ 2) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082E0AtanDown ^ 2)) = N3.frac (-31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082E0AtanH3 = N3.frac (35279291443871824072373561675711664285504917935) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_276cfb3b7ddb6451
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082E0AtanH4 = N3.frac (207504750881731381401743) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6fd8d9a61d483947
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-31041596059223111209 : Int) * (207504750881731381401743 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-6441278657240426259859438309048619995437287 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082E0AtanDown ^ 2)) * q11EdgeS001G015082E0AtanH4) = N3.frac (-6441278657240426259859438309048619995437287) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-6441278657240426259859438309048619995437287 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35279291443871824072373561675711664285504917935 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082E0AtanDown ^ 2)) * q11EdgeS001G015082E0AtanH4)) = N3.frac (35279291443871824072373561675711664285504917935) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35279291443871824072373561675711664285504917935 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35279291443871824072373561675711664285504917935 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082E0AtanDown ^ 2)) * q11EdgeS001G015082E0AtanH4)) = q11EdgeS001G015082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082E0AtanDown ^ 2) 3 2 q11EdgeS001G015082E0AtanH4 q11EdgeS001G015082E0AtanH3 q11EdgeS001G015082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_12078b76038b5334 : q11EdgeS001G015082E0AtanH2 = N3.frac (4665335132512566968230096173420159078192883448171402404643295857509597) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G015082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E0AtanH2_exact : hsum (-q11EdgeS001G015082E0AtanDown ^ 2) 2 4 = q11EdgeS001G015082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G015082E0AtanDown = N3.frac (5571498547) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5571498547 : Int) * (5571498547 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31041596059223111209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanDown) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E0AtanDown ^ 2) = (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanDown) := pow_two q11EdgeS001G015082E0AtanDown
  have hBridge8 : (q11EdgeS001G015082E0AtanDown ^ 2) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082E0AtanDown ^ 2)) = N3.frac (-31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082E0AtanH2 = N3.frac (4665335132512566968230096173420159078192883448171402404643295857509597) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_12078b76038b5334
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082E0AtanH3 = N3.frac (35279291443871824072373561675711664285504917935) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_276cfb3b7ddb6451
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-31041596059223111209 : Int) * (35279291443871824072373561675711664285504917935 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-1095125514256275239192838081198387202950364606750355541580923633415 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082E0AtanDown ^ 2)) * q11EdgeS001G015082E0AtanH3) = N3.frac (-1095125514256275239192838081198387202950364606750355541580923633415) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-1095125514256275239192838081198387202950364606750355541580923633415 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4665335132512566968230096173420159078192883448171402404643295857509597 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082E0AtanDown ^ 2)) * q11EdgeS001G015082E0AtanH3)) = N3.frac (4665335132512566968230096173420159078192883448171402404643295857509597) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4665335132512566968230096173420159078192883448171402404643295857509597 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4665335132512566968230096173420159078192883448171402404643295857509597 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082E0AtanDown ^ 2)) * q11EdgeS001G015082E0AtanH3)) = q11EdgeS001G015082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082E0AtanDown ^ 2) 2 3 q11EdgeS001G015082E0AtanH3 q11EdgeS001G015082E0AtanH2 q11EdgeS001G015082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4f61c6fc33bae999 : q11EdgeS001G015082E0AtanH1 = N3.frac (146903715092981357122372633146445980528962651338716261417394592621348433671923476596698225307) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G015082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E0AtanH1_exact : hsum (-q11EdgeS001G015082E0AtanDown ^ 2) 1 5 = q11EdgeS001G015082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G015082E0AtanDown = N3.frac (5571498547) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5571498547 : Int) * (5571498547 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31041596059223111209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanDown) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E0AtanDown ^ 2) = (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanDown) := pow_two q11EdgeS001G015082E0AtanDown
  have hBridge8 : (q11EdgeS001G015082E0AtanDown ^ 2) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082E0AtanDown ^ 2)) = N3.frac (-31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082E0AtanH1 = N3.frac (146903715092981357122372633146445980528962651338716261417394592621348433671923476596698225307) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4f61c6fc33bae999
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082E0AtanH2 = N3.frac (4665335132512566968230096173420159078192883448171402404643295857509597) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_12078b76038b5334
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-31041596059223111209 : Int) * (4665335132512566968230096173420159078192883448171402404643295857509597 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-144819448664357230130789985606005471940223329043511675401796066420966404742391880915772773 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082E0AtanDown ^ 2)) * q11EdgeS001G015082E0AtanH2) = N3.frac (-144819448664357230130789985606005471940223329043511675401796066420966404742391880915772773) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-144819448664357230130789985606005471940223329043511675401796066420966404742391880915772773 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146903715092981357122372633146445980528962651338716261417394592621348433671923476596698225307 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082E0AtanDown ^ 2)) * q11EdgeS001G015082E0AtanH2)) = N3.frac (146903715092981357122372633146445980528962651338716261417394592621348433671923476596698225307) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146903715092981357122372633146445980528962651338716261417394592621348433671923476596698225307 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146903715092981357122372633146445980528962651338716261417394592621348433671923476596698225307 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082E0AtanDown ^ 2)) * q11EdgeS001G015082E0AtanH2)) = q11EdgeS001G015082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082E0AtanDown ^ 2) 1 4 q11EdgeS001G015082E0AtanH2 q11EdgeS001G015082E0AtanH1 q11EdgeS001G015082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0e0a336455ecc454 : q11EdgeS001G015082E0AtanH0 = N3.frac (8328444724711288581089048173776243863415127737924621139357592097357767219571523080541837792589579883538221005277997) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G015082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E0AtanH0_exact : hsum (-q11EdgeS001G015082E0AtanDown ^ 2) 0 6 = q11EdgeS001G015082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G015082E0AtanDown = N3.frac (5571498547) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5571498547 : Int) * (5571498547 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31041596059223111209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanDown) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082E0AtanDown ^ 2) = (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanDown) := pow_two q11EdgeS001G015082E0AtanDown
  have hBridge8 : (q11EdgeS001G015082E0AtanDown ^ 2) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082E0AtanDown ^ 2)) = N3.frac (-31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082E0AtanH0 = N3.frac (8328444724711288581089048173776243863415127737924621139357592097357767219571523080541837792589579883538221005277997) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0e0a336455ecc454
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082E0AtanH1 = N3.frac (146903715092981357122372633146445980528962651338716261417394592621348433671923476596698225307) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4f61c6fc33bae999
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-31041596059223111209 : Int) * (146903715092981357122372633146445980528962651338716261417394592621348433671923476596698225307 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-4560125783515524779291300527810203638174054809923093091189436193955554979126014218320445519321037811569399166163 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082E0AtanDown ^ 2)) * q11EdgeS001G015082E0AtanH1) = N3.frac (-4560125783515524779291300527810203638174054809923093091189436193955554979126014218320445519321037811569399166163) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-4560125783515524779291300527810203638174054809923093091189436193955554979126014218320445519321037811569399166163 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8328444724711288581089048173776243863415127737924621139357592097357767219571523080541837792589579883538221005277997 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082E0AtanDown ^ 2)) * q11EdgeS001G015082E0AtanH1)) = N3.frac (8328444724711288581089048173776243863415127737924621139357592097357767219571523080541837792589579883538221005277997) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8328444724711288581089048173776243863415127737924621139357592097357767219571523080541837792589579883538221005277997 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8328444724711288581089048173776243863415127737924621139357592097357767219571523080541837792589579883538221005277997 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082E0AtanDown ^ 2)) * q11EdgeS001G015082E0AtanH1)) = q11EdgeS001G015082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082E0AtanDown ^ 2) 0 5 q11EdgeS001G015082E0AtanH1 q11EdgeS001G015082E0AtanH0 q11EdgeS001G015082E0AtanH1_exact hBridge33
theorem q11EdgeS001G015082E0AtanP0_exact : (q11EdgeS001G015082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G015082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G015082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1f69a7650c1b4c5c : q11EdgeS001G015082E0AtanP1 = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G015082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E0AtanP1_exact : (q11EdgeS001G015082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G015082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G015082E0AtanP1 = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1f69a7650c1b4c5c
  have hBridge2 : q11EdgeS001G015082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082E0AtanDown = N3.frac (5571498547) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5571498547 : Int) * (5571498547 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31041596059223111209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanDown) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082E0AtanDown ^ 2) = (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanDown) := pow_two q11EdgeS001G015082E0AtanDown
  have hBridge10 : (q11EdgeS001G015082E0AtanDown ^ 2) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (31041596059223111209 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31041596059223111209 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082E0AtanP0 * (q11EdgeS001G015082E0AtanDown ^ 2)) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31041596059223111209 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (31041596059223111209 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082E0AtanP0 * (q11EdgeS001G015082E0AtanDown ^ 2)) = q11EdgeS001G015082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082E0AtanDown ^ 2) 0 q11EdgeS001G015082E0AtanP0 q11EdgeS001G015082E0AtanP1 q11EdgeS001G015082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6ebdce3e7d0c77bf : q11EdgeS001G015082E0AtanP2 = N3.frac (963580685903975787533076029273581441681) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G015082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E0AtanP2_exact : (q11EdgeS001G015082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G015082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G015082E0AtanP2 = N3.frac (963580685903975787533076029273581441681) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6ebdce3e7d0c77bf
  have hBridge2 : q11EdgeS001G015082E0AtanP1 = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1f69a7650c1b4c5c
  have hBridge3 : q11EdgeS001G015082E0AtanDown = N3.frac (5571498547) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5571498547 : Int) * (5571498547 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31041596059223111209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanDown) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082E0AtanDown ^ 2) = (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanDown) := pow_two q11EdgeS001G015082E0AtanDown
  have hBridge10 : (q11EdgeS001G015082E0AtanDown ^ 2) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31041596059223111209 : Int) * (31041596059223111209 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (963580685903975787533076029273581441681 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082E0AtanP1 * (q11EdgeS001G015082E0AtanDown ^ 2)) = N3.frac (963580685903975787533076029273581441681) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (963580685903975787533076029273581441681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (963580685903975787533076029273581441681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082E0AtanP1 * (q11EdgeS001G015082E0AtanDown ^ 2)) = q11EdgeS001G015082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082E0AtanDown ^ 2) 1 q11EdgeS001G015082E0AtanP1 q11EdgeS001G015082E0AtanP2 q11EdgeS001G015082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_09405a686c481ab3 : q11EdgeS001G015082E0AtanP3 = N3.frac (29911082422300357310519239498309406033280616082392410902329) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G015082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E0AtanP3_exact : (q11EdgeS001G015082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G015082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G015082E0AtanP3 = N3.frac (29911082422300357310519239498309406033280616082392410902329) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_09405a686c481ab3
  have hBridge2 : q11EdgeS001G015082E0AtanP2 = N3.frac (963580685903975787533076029273581441681) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6ebdce3e7d0c77bf
  have hBridge3 : q11EdgeS001G015082E0AtanDown = N3.frac (5571498547) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5571498547 : Int) * (5571498547 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31041596059223111209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanDown) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082E0AtanDown ^ 2) = (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanDown) := pow_two q11EdgeS001G015082E0AtanDown
  have hBridge10 : (q11EdgeS001G015082E0AtanDown ^ 2) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (963580685903975787533076029273581441681 : Int) * (31041596059223111209 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (29911082422300357310519239498309406033280616082392410902329 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082E0AtanP2 * (q11EdgeS001G015082E0AtanDown ^ 2)) = N3.frac (29911082422300357310519239498309406033280616082392410902329) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29911082422300357310519239498309406033280616082392410902329 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (29911082422300357310519239498309406033280616082392410902329 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082E0AtanP2 * (q11EdgeS001G015082E0AtanDown ^ 2)) = q11EdgeS001G015082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082E0AtanDown ^ 2) 2 q11EdgeS001G015082E0AtanP2 q11EdgeS001G015082E0AtanP3 q11EdgeS001G015082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ba7327f0249f84aa : q11EdgeS001G015082E0AtanP4 = N3.frac (928487738247176442966243945335080331427542760060441414047651934730254404105761) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G015082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E0AtanP4_exact : (q11EdgeS001G015082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G015082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G015082E0AtanP4 = N3.frac (928487738247176442966243945335080331427542760060441414047651934730254404105761) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ba7327f0249f84aa
  have hBridge2 : q11EdgeS001G015082E0AtanP3 = N3.frac (29911082422300357310519239498309406033280616082392410902329) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_09405a686c481ab3
  have hBridge3 : q11EdgeS001G015082E0AtanDown = N3.frac (5571498547) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5571498547 : Int) * (5571498547 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31041596059223111209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanDown) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082E0AtanDown ^ 2) = (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanDown) := pow_two q11EdgeS001G015082E0AtanDown
  have hBridge10 : (q11EdgeS001G015082E0AtanDown ^ 2) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29911082422300357310519239498309406033280616082392410902329 : Int) * (31041596059223111209 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (928487738247176442966243945335080331427542760060441414047651934730254404105761 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082E0AtanP3 * (q11EdgeS001G015082E0AtanDown ^ 2)) = N3.frac (928487738247176442966243945335080331427542760060441414047651934730254404105761) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (928487738247176442966243945335080331427542760060441414047651934730254404105761 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (928487738247176442966243945335080331427542760060441414047651934730254404105761 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082E0AtanP3 * (q11EdgeS001G015082E0AtanDown ^ 2)) = q11EdgeS001G015082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082E0AtanDown ^ 2) 3 q11EdgeS001G015082E0AtanP3 q11EdgeS001G015082E0AtanP4 q11EdgeS001G015082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b7570dba55292f0e : q11EdgeS001G015082E0AtanP5 = N3.frac (28821741316610531861680599400572559283322264867603100561198261532288231545325640225773509900575049) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G015082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E0AtanP5_exact : (q11EdgeS001G015082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G015082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G015082E0AtanP5 = N3.frac (28821741316610531861680599400572559283322264867603100561198261532288231545325640225773509900575049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b7570dba55292f0e
  have hBridge2 : q11EdgeS001G015082E0AtanP4 = N3.frac (928487738247176442966243945335080331427542760060441414047651934730254404105761) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ba7327f0249f84aa
  have hBridge3 : q11EdgeS001G015082E0AtanDown = N3.frac (5571498547) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5571498547 : Int) * (5571498547 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31041596059223111209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanDown) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082E0AtanDown ^ 2) = (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanDown) := pow_two q11EdgeS001G015082E0AtanDown
  have hBridge10 : (q11EdgeS001G015082E0AtanDown ^ 2) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (928487738247176442966243945335080331427542760060441414047651934730254404105761 : Int) * (31041596059223111209 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (28821741316610531861680599400572559283322264867603100561198261532288231545325640225773509900575049 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082E0AtanP4 * (q11EdgeS001G015082E0AtanDown ^ 2)) = N3.frac (28821741316610531861680599400572559283322264867603100561198261532288231545325640225773509900575049) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28821741316610531861680599400572559283322264867603100561198261532288231545325640225773509900575049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (28821741316610531861680599400572559283322264867603100561198261532288231545325640225773509900575049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082E0AtanP4 * (q11EdgeS001G015082E0AtanDown ^ 2)) = q11EdgeS001G015082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082E0AtanDown ^ 2) 4 q11EdgeS001G015082E0AtanP4 q11EdgeS001G015082E0AtanP5 q11EdgeS001G015082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_358509dcb53e90c6 : q11EdgeS001G015082E0AtanP6 = N3.frac (894672851673645410626072655015363497896826700535068767207901796196687192208626893380572397045759283626222659977624241) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G015082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E0AtanP6_exact : (q11EdgeS001G015082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G015082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G015082E0AtanP6 = N3.frac (894672851673645410626072655015363497896826700535068767207901796196687192208626893380572397045759283626222659977624241) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_358509dcb53e90c6
  have hBridge2 : q11EdgeS001G015082E0AtanP5 = N3.frac (28821741316610531861680599400572559283322264867603100561198261532288231545325640225773509900575049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b7570dba55292f0e
  have hBridge3 : q11EdgeS001G015082E0AtanDown = N3.frac (5571498547) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5571498547 : Int) * (5571498547 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (31041596059223111209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanDown) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082E0AtanDown ^ 2) = (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanDown) := pow_two q11EdgeS001G015082E0AtanDown
  have hBridge10 : (q11EdgeS001G015082E0AtanDown ^ 2) = N3.frac (31041596059223111209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28821741316610531861680599400572559283322264867603100561198261532288231545325640225773509900575049 : Int) * (31041596059223111209 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (894672851673645410626072655015363497896826700535068767207901796196687192208626893380572397045759283626222659977624241 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082E0AtanP5 * (q11EdgeS001G015082E0AtanDown ^ 2)) = N3.frac (894672851673645410626072655015363497896826700535068767207901796196687192208626893380572397045759283626222659977624241) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (894672851673645410626072655015363497896826700535068767207901796196687192208626893380572397045759283626222659977624241 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (894672851673645410626072655015363497896826700535068767207901796196687192208626893380572397045759283626222659977624241 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082E0AtanP5 * (q11EdgeS001G015082E0AtanDown ^ 2)) = q11EdgeS001G015082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082E0AtanDown ^ 2) 5 q11EdgeS001G015082E0AtanP5 q11EdgeS001G015082E0AtanP6 q11EdgeS001G015082E0AtanP5_exact hBridge19
def q11EdgeS001G015082E0AtanSeries : QI := ⟨((11394596761844840144908255302601985148137934542535186371818650522666105254024485595183573647134241609738516205845479184030847646284480534210420046373 : Rat) / (45045 * 2 ^ 481)), ((11394596762100624947701192431818819675829700116338289953804574512827026893746347842100399897005875004377772652075923956367407659682611533771166287323 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G015082E0AtanShifted : QI := ⟨((11394596761844840144908255302601985148137934542535186371818650522666105254024485595183573647134241609738516205845479184030847646284480534210420046373 : Rat) / (45045 * 2 ^ 481)), ((11394596762100624947701192431818819675829700116338289953804574512827026893746347842100399897005875004377772652075923956367407659682611533771166287323 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G015082E0AtanPositive : QI := ⟨((8208723718322171656733164982177570318129907766878186383676712666949064997089536748122442987216252998062247737535179073342672808485718411911992752332958786334887889 : Rat) / (859165191650390625 * 2 ^ 481)), ((8208723718327050364698999194742165983648050582391099808061981450967092453270612216173973347430925025997703981629176928161884845658451120134267547514132786276069423 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS001G015082E0AtanValue : QI := ⟨((420640307307 : Rat) / 274877906944), ((841280614615 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e35476268ecf666e : q11EdgeS001G015082E0AtanSeries.lo = N3.frac (11394596761844840144908255302601985148137934542535186371818650522666105254024485595183573647134241609738516205845479184030847646284480534210420046373) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G015082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aa594618527c5ed2 : q11EdgeS001G015082E0AtanSeries.hi = N3.frac (11394596762100624947701192431818819675829700116338289953804574512827026893746347842100399897005875004377772652075923956367407659682611533771166287323) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G015082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E0AtanSeries_exact : atser q11EdgeS001G015082E0AtanRatio = q11EdgeS001G015082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G015082E0AtanRatio q11EdgeS001G015082E0AtanDown q11EdgeS001G015082E0AtanUp q11EdgeS001G015082E0AtanH0 q11EdgeS001G015082E0AtanP6 q11EdgeS001G015082E0AtanSeries
    q11EdgeS001G015082E0AtanDown_exact q11EdgeS001G015082E0AtanUp_exact q11EdgeS001G015082E0AtanH0_exact q11EdgeS001G015082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082E0AtanDown = N3.frac (5571498547) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G015082E0AtanUp = N3.frac (44571988377) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G015082E0AtanH0 = N3.frac (8328444724711288581089048173776243863415127737924621139357592097357767219571523080541837792589579883538221005277997) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0e0a336455ecc454
  have hBridge7 : q11EdgeS001G015082E0AtanP6 = N3.frac (894672851673645410626072655015363497896826700535068767207901796196687192208626893380572397045759283626222659977624241) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_358509dcb53e90c6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (5571498547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5571498547 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G015082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5571498547 : Int) * (8328444724711288581089048173776243863415127737924621139357592097357767219571523080541837792589579883538221005277997 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (46401917682498759324035323577807346188135050649666423473456308883847482603006970805815813234122531688473627549871239616570359 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanH0) = N3.frac (46401917682498759324035323577807346188135050649666423473456308883847482603006970805815813234122531688473627549871239616570359) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5571498547 : Int) * (894672851673645410626072655015363497896826700535068767207901796196687192208626893380572397045759283626222659977624241 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (4984668493140061923496382157734529991209007517941939759043906104428532817603874457334983028168754941235260441163808511243477827 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanP6) = N3.frac (4984668493140061923496382157734529991209007517941939759043906104428532817603874457334983028168754941235260441163808511243477827) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4984668493140061923496382157734529991209007517941939759043906104428532817603874457334983028168754941235260441163808511243477827 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (4984668493140061923496382157734529991209007517941939759043906104428532817603874457334983028168754941235260441163808511243477827 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanP6) / (13 : Rat)) = N3.frac (4984668493140061923496382157734529991209007517941939759043906104428532817603874457334983028168754941235260441163808511243477827) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((46401917682498759324035323577807346188135050649666423473456308883847482603006970805815813234122531688473627549871239616570359 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (4984668493140061923496382157734529991209007517941939759043906104428532817603874457334983028168754941235260441163808511243477827 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (11394596761844840144908255302601985148137934542535186371818650522666105254024485595183573647134241609738516205845479184030847646284480534210420046373 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanH0) - ((q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanP6) / (13 : Rat))) = N3.frac (11394596761844840144908255302601985148137934542535186371818650522666105254024485595183573647134241609738516205845479184030847646284480534210420046373) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((46401917682498759324035323577807346188135050649666423473456308883847482603006970805815813234122531688473627549871239616570359 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (4984668493140061923496382157734529991209007517941939759043906104428532817603874457334983028168754941235260441163808511243477827 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (11394596761844840179452007960062614277967862895635479210897072622003747784198754898873306073129091599069948591054950926791202503549673517127721387483 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanH0) + ((q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanP6) / (13 : Rat))) = N3.frac (11394596761844840179452007960062614277967862895635479210897072622003747784198754898873306073129091599069948591054950926791202503549673517127721387483) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((44571988377 : Int) * 137438953472 - (5571498547 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G015082E0AtanUp - q11EdgeS001G015082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((11394596761844840179452007960062614277967862895635479210897072622003747784198754898873306073129091599069948591054950926791202503549673517127721387483 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (11394596762100624947701192431818819675829700116338289953804574512827026893746347842100399897005875004377772652075923956367407659682611533771166287323 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanH0) + ((q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G015082E0AtanUp - q11EdgeS001G015082E0AtanDown)) = N3.frac (11394596762100624947701192431818819675829700116338289953804574512827026893746347842100399897005875004377772652075923956367407659682611533771166287323) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G015082E0AtanSeries.lo = N3.frac (11394596761844840144908255302601985148137934542535186371818650522666105254024485595183573647134241609738516205845479184030847646284480534210420046373) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e35476268ecf666e
  have hBridge52 : q11EdgeS001G015082E0AtanSeries.hi = N3.frac (11394596762100624947701192431818819675829700116338289953804574512827026893746347842100399897005875004377772652075923956367407659682611533771166287323) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_aa594618527c5ed2
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (11394596761844840144908255302601985148137934542535186371818650522666105254024485595183573647134241609738516205845479184030847646284480534210420046373 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (11394596761844840144908255302601985148137934542535186371818650522666105254024485595183573647134241609738516205845479184030847646284480534210420046373 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanH0) - ((q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanP6) / (13 : Rat))) = q11EdgeS001G015082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (11394596762100624947701192431818819675829700116338289953804574512827026893746347842100399897005875004377772652075923956367407659682611533771166287323 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (11394596762100624947701192431818819675829700116338289953804574512827026893746347842100399897005875004377772652075923956367407659682611533771166287323 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanH0) + ((q11EdgeS001G015082E0AtanDown * q11EdgeS001G015082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G015082E0AtanUp - q11EdgeS001G015082E0AtanDown)) = q11EdgeS001G015082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ac0ec77b8df68390 : q11EdgeS001G015082E0AtanShifted.lo = N3.frac (11394596761844840144908255302601985148137934542535186371818650522666105254024485595183573647134241609738516205845479184030847646284480534210420046373) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G015082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_462d8aa2112addf2 : q11EdgeS001G015082E0AtanShifted.hi = N3.frac (11394596762100624947701192431818819675829700116338289953804574512827026893746347842100399897005875004377772652075923956367407659682611533771166287323) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G015082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E0AtanShifted_exact : atanS q11EdgeS001G015082E0AtanReduced = q11EdgeS001G015082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G015082E0AtanReduced q11EdgeS001G015082E0AtanRatio q11EdgeS001G015082E0AtanIndex q11EdgeS001G015082E0AtanSeries q11EdgeS001G015082E0AtanShifted
    q11EdgeS001G015082E0AtanIndex_exact q11EdgeS001G015082E0AtanRatio_exact q11EdgeS001G015082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082E0AtanSeries.lo = N3.frac (11394596761844840144908255302601985148137934542535186371818650522666105254024485595183573647134241609738516205845479184030847646284480534210420046373) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e35476268ecf666e
  have hBridge5 : q11EdgeS001G015082E0AtanSeries.hi = N3.frac (11394596762100624947701192431818819675829700116338289953804574512827026893746347842100399897005875004377772652075923956367407659682611533771166287323) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_aa594618527c5ed2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (11394596761844840144908255302601985148137934542535186371818650522666105254024485595183573647134241609738516205845479184030847646284480534210420046373 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (11394596761844840144908255302601985148137934542535186371818650522666105254024485595183573647134241609738516205845479184030847646284480534210420046373 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G015082E0AtanSeries.lo) = N3.frac (11394596761844840144908255302601985148137934542535186371818650522666105254024485595183573647134241609738516205845479184030847646284480534210420046373) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (11394596762100624947701192431818819675829700116338289953804574512827026893746347842100399897005875004377772652075923956367407659682611533771166287323 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (11394596762100624947701192431818819675829700116338289953804574512827026893746347842100399897005875004377772652075923956367407659682611533771166287323 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G015082E0AtanSeries.hi) = N3.frac (11394596762100624947701192431818819675829700116338289953804574512827026893746347842100399897005875004377772652075923956367407659682611533771166287323) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G015082E0AtanShifted.lo = N3.frac (11394596761844840144908255302601985148137934542535186371818650522666105254024485595183573647134241609738516205845479184030847646284480534210420046373) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ac0ec77b8df68390
  have hBridge17 : q11EdgeS001G015082E0AtanShifted.hi = N3.frac (11394596762100624947701192431818819675829700116338289953804574512827026893746347842100399897005875004377772652075923956367407659682611533771166287323) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_462d8aa2112addf2
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (11394596761844840144908255302601985148137934542535186371818650522666105254024485595183573647134241609738516205845479184030847646284480534210420046373 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (11394596761844840144908255302601985148137934542535186371818650522666105254024485595183573647134241609738516205845479184030847646284480534210420046373 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G015082E0AtanSeries.lo) = q11EdgeS001G015082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (11394596762100624947701192431818819675829700116338289953804574512827026893746347842100399897005875004377772652075923956367407659682611533771166287323 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (11394596762100624947701192431818819675829700116338289953804574512827026893746347842100399897005875004377772652075923956367407659682611533771166287323 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G015082E0AtanSeries.hi) = q11EdgeS001G015082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G015082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_697e42c0bcdbe41b : q11EdgeS001G015082E0AtanPositive.lo = N3.frac (8208723718322171656733164982177570318129907766878186383676712666949064997089536748122442987216252998062247737535179073342672808485718411911992752332958786334887889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G015082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3a98a435c7b5b4b : q11EdgeS001G015082E0AtanPositive.hi = N3.frac (8208723718327050364698999194742165983648050582391099808061981450967092453270612216173973347430925025997703981629176928161884845658451120134267547514132786276069423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G015082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082E0AtanPositive_exact : atanP q11EdgeS001G015082E0AtanMagnitude = q11EdgeS001G015082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G015082E0AtanMagnitude q11EdgeS001G015082E0AtanReduced q11EdgeS001G015082E0AtanShifted q11EdgeS001G015082E0AtanPositive
    q11EdgeS001G015082E0AtanReduced_exact q11EdgeS001G015082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082E0AtanMagnitude = N3.frac (12030637518508880015441) (487697830650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt7 : (1 : Int) * 487697830650000000000 < (12030637518508880015441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11542939687858880015440 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G015082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G015082E0AtanShifted.lo = N3.frac (11394596761844840144908255302601985148137934542535186371818650522666105254024485595183573647134241609738516205845479184030847646284480534210420046373) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ac0ec77b8df68390
  have hBridge24 : q11EdgeS001G015082E0AtanShifted.hi = N3.frac (11394596762100624947701192431818819675829700116338289953804574512827026893746347842100399897005875004377772652075923956367407659682611533771166287323) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_462d8aa2112addf2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (11394596762100624947701192431818819675829700116338289953804574512827026893746347842100399897005875004377772652075923956367407659682611533771166287323 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8208723718322171656733164982177570318129907766878186383676712666949064997089536748122442987216252998062247737535179073342672808485718411911992752332958786334887889 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082E0AtanShifted.hi) = N3.frac (8208723718322171656733164982177570318129907766878186383676712666949064997089536748122442987216252998062247737535179073342672808485718411911992752332958786334887889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (11394596761844840144908255302601985148137934542535186371818650522666105254024485595183573647134241609738516205845479184030847646284480534210420046373 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8208723718327050364698999194742165983648050582391099808061981450967092453270612216173973347430925025997703981629176928161884845658451120134267547514132786276069423 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082E0AtanShifted.lo) = N3.frac (8208723718327050364698999194742165983648050582391099808061981450967092453270612216173973347430925025997703981629176928161884845658451120134267547514132786276069423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G015082E0AtanPositive.lo = N3.frac (8208723718322171656733164982177570318129907766878186383676712666949064997089536748122442987216252998062247737535179073342672808485718411911992752332958786334887889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_697e42c0bcdbe41b
  have hBridge46 : q11EdgeS001G015082E0AtanPositive.hi = N3.frac (8208723718327050364698999194742165983648050582391099808061981450967092453270612216173973347430925025997703981629176928161884845658451120134267547514132786276069423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f3a98a435c7b5b4b
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8208723718322171656733164982177570318129907766878186383676712666949064997089536748122442987216252998062247737535179073342672808485718411911992752332958786334887889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8208723718322171656733164982177570318129907766878186383676712666949064997089536748122442987216252998062247737535179073342672808485718411911992752332958786334887889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082E0AtanShifted.hi) = q11EdgeS001G015082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8208723718327050364698999194742165983648050582391099808061981450967092453270612216173973347430925025997703981629176928161884845658451120134267547514132786276069423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8208723718327050364698999194742165983648050582391099808061981450967092453270612216173973347430925025997703981629176928161884845658451120134267547514132786276069423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082E0AtanShifted.lo) = q11EdgeS001G015082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G015082E0AtanValue_exact : atanI q11EdgeS001G015082E0AtanArgument = q11EdgeS001G015082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G015082E0AtanArgument q11EdgeS001G015082E0AtanMagnitude q11EdgeS001G015082E0AtanPositive q11EdgeS001G015082E0AtanValue
    q11EdgeS001G015082E0AtanMagnitude_exact q11EdgeS001G015082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082E0AtanArgument = N3.frac (12030637518508880015441) (487697830650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (487697830650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487697830649999999999 rfl
  have hInt7 : (0 : Int) * 487697830650000000000 ≤ (12030637518508880015441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12030637518508880015441 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G015082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082E0AtanPositive.lo = N3.frac (8208723718322171656733164982177570318129907766878186383676712666949064997089536748122442987216252998062247737535179073342672808485718411911992752332958786334887889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_697e42c0bcdbe41b
  have hBridge10 : q11EdgeS001G015082E0AtanPositive.hi = N3.frac (8208723718327050364698999194742165983648050582391099808061981450967092453270612216173973347430925025997703981629176928161884845658451120134267547514132786276069423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f3a98a435c7b5b4b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1682561229228 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8208723718322171656733164982177570318129907766878186383676712666949064997089536748122442987216252998062247737535179073342672808485718411911992752332958786334887889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 472764118591509455537684485346367467952152692053908543145464711620912558989713976208514820922940573550100043173134415881782399834418629715786297393967892858404864 rfl
  have hInt13 : (8208723718322171656733164982177570318129907766878186383676712666949064997089536748122442987216252998062247737535179073342672808485718411911992752332958786334887889 : Int) * 1099511627776 < ((1682561229228 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4891431264441627677587012140021109042761256859045625510292749599838623801756148693099925899158197878632456266044843540063249874963918956176770502606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS001G015082E0AtanPositive.lo) = N3.frac (1682561229228) 1099511627776 := root129_rdn_cert (1682561229228 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1682561229230 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8208723718327050364698999194742165983648050582391099808061981450967092453270612216173973347430925025997703981629176928161884845658451120134267547514132786276069423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 472764872516485173062759601106132502281846734963547360648792474476176681883080714417744334130241730382311437679109649421111024666300315052855003411404597911093247 rfl
  have hInt17 : (8208723718327050364698999194742165983648050582391099808061981450967092453270612216173973347430925025997703981629176928161884845658451120134267547514132786276069423 : Int) * 1099511627776 ≤ (1682561229230 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4891430510516651960061937024261344008431562816135986692789421836983359678862781954890696385950896721800244871538868306523921250132037270839701796588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS001G015082E0AtanPositive.hi) = N3.frac (1682561229230) 1099511627776 := root129_rup_cert (1682561229230 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G015082E0AtanValue.lo = N3.frac (420640307307) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G015082E0AtanValue.hi = N3.frac (841280614615) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1682561229228 : Int) * 274877906944 = (420640307307 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G015082E0AtanPositive.lo) = q11EdgeS001G015082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1682561229230 : Int) * 549755813888 = (841280614615 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G015082E0AtanPositive.hi) = q11EdgeS001G015082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G015082E0 : EV := ⟨⟨((-40231196259 : Rat) / 274877906944), ((-160924784761 : Rat) / 1099511627776)⟩, ⟨((964301407091 : Rat) / 1099511627776), ((964301407205 : Rat) / 1099511627776)⟩, ⟨((420640307307 : Rat) / 274877906944), ((841280614615 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G015082E0AtU_exact : edge q11EdgeS001G015082E0U q11EdgeS001G015082Y = q11EdgeS001G015082E0 := by
  refine q11Edge082_exact q11EdgeS001G015082E0U q11EdgeS001G015082Y q11EdgeS001G015082E0LogArgument q11EdgeS001G015082E0AtanArgument q11EdgeS001G015082E0LogValue q11EdgeS001G015082E0AtanValue q11EdgeS001G015082E0
    q11EdgeS001G015082E0LogArgument_exact q11EdgeS001G015082E0AtanArgument_exact q11EdgeS001G015082E0LogValue_exact q11EdgeS001G015082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082E0U = N3.frac (12030637518508880015441) (5009071115120639045000) := rfl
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
  have hInt18 : (0 : Int) * 5009071115120639045000 ≤ (12030637518508880015441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12030637518508880015441 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G015082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001814223024127809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001814223024127808 rfl
  have hInt22 : (0 : Int) * 1001814223024127809 ≤ (97539566130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97539566130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G015082E0LogValue.lo = N3.frac (964301407091) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G015082E0LogValue.hi = N3.frac (964301407205) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (964301407091 : Int) * (1099511627776 : Int) = (964301407091 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E0LogValue.lo) = N3.frac (964301407091) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (964301407205 : Int) * (1099511627776 : Int) = (964301407205 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E0LogValue.hi) = N3.frac (964301407205) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G015082E0AtanValue.lo = N3.frac (420640307307) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G015082E0AtanValue.hi = N3.frac (841280614615) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((964301407091 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-135210220685 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E0LogValue.lo) - (1 : Rat)) = N3.frac (-135210220685) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1101506387086407464596258422784000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12030637518508880015441 : Int) * (-135210220685 : Int) * (1101506387086407464596258422784000 : Int) = (-325333030771765287803992763519417 : Int) * 5009071115120639045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E0LogValue.lo) - (1 : Rat))) = N3.frac (-325333030771765287803992763519417) (1101506387086407464596258422784000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2151379662278139579289567232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (97539566130000000 : Int) * (420640307307 : Int) * (2151379662278139579289567232 : Int) = (320539633371208193061796875 : Int) * 1001814223024127809 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G015082Y * q11EdgeS001G015082E0AtanValue.lo) = N3.frac (320539633371208193061796875) (2151379662278139579289567232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1101506387086407464596258422784000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2151379662278139579289567232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1101506387086407464596258422784000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-325333030771765287803992763519417 : Int) * 2151379662278139579289567232 + (320539633371208193061796875 : Int) * 1101506387086407464596258422784000) * (1101506387086407464596258422784000 : Int) = (-161216738485706692956352763519417 : Int) * 1101506387086407464596258422784000 * 2151379662278139579289567232 := rfl
  have hBridge57 : ((q11EdgeS001G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082E0AtanValue.lo)) = N3.frac (-161216738485706692956352763519417) (1101506387086407464596258422784000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((964301407205 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-135210220571 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E0LogValue.hi) - (1 : Rat)) = N3.frac (-135210220571) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5507531935432037322981292113920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12030637518508880015441 : Int) * (-135210220571 : Int) * (5507531935432037322981292113920000 : Int) = (-1626665152487333761909951495836811 : Int) * 5009071115120639045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E0LogValue.hi) - (1 : Rat))) = N3.frac (-1626665152487333761909951495836811) (5507531935432037322981292113920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4302759324556279158579134464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (97539566130000000 : Int) * (841280614615 : Int) * (4302759324556279158579134464 : Int) = (641079266743178413983984375 : Int) * 1001814223024127809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G015082Y * q11EdgeS001G015082E0AtanValue.hi) = N3.frac (641079266743178413983984375) (4302759324556279158579134464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5507531935432037322981292113920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4302759324556279158579134464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5507531935432037322981292113920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1626665152487333761909951495836811 : Int) * 4302759324556279158579134464 + (641079266743178413983984375 : Int) * 5507531935432037322981292113920000) * (5507531935432037322981292113920000 : Int) = (-806083691056065392010451495836811 : Int) * 5507531935432037322981292113920000 * 4302759324556279158579134464 := rfl
  have hBridge77 : ((q11EdgeS001G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082E0AtanValue.hi)) = N3.frac (-806083691056065392010451495836811) (5507531935432037322981292113920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1101506387086407464596258422784000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-160924785036 : Int) * 1101506387086407464596258422784000 ≤ (-161216738485706692956352763519417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 504056315521406479109428407697408 rfl
  have hInt80 : (-161216738485706692956352763519417 : Int) * 1099511627776 < ((-160924785036 : Int)+1) * 1101506387086407464596258422784000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 597450071565000985486830015086591 rfl
  have hBridge81 : (rdn ((q11EdgeS001G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082E0AtanValue.lo))) = N3.frac (-160924785036) 1099511627776 := root129_rdn_cert (-160924785036 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5507531935432037322981292113920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-160924784761 : Int)-1) * 5507531935432037322981292113920000 < (-806083691056065392010451495836811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2501136032604040192997834216177663 rfl
  have hInt84 : (-806083691056065392010451495836811 : Int) * 1099511627776 ≤ (-160924784761 : Int) * 5507531935432037322981292113920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3006395902827997129983457897742336 rfl
  have hBridge85 : (rup ((q11EdgeS001G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082E0AtanValue.hi))) = N3.frac (-160924784761) 1099511627776 := root129_rup_cert (-160924784761 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G015082E0.g.lo = N3.frac (-40231196259) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-160924785036 : Int) * 274877906944 = (-40231196259 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082E0AtanValue.lo))) = q11EdgeS001G015082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G015082E0.g.hi = N3.frac (-160924784761) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-160924784761 : Int) * 1099511627776 = (-160924784761 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082E0AtanValue.hi))) = q11EdgeS001G015082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G015082E0.l.lo = N3.frac (964301407091) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (964301407091 : Int) * 1099511627776 = (964301407091 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E0LogValue.lo) = q11EdgeS001G015082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G015082E0.l.hi = N3.frac (964301407205) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (964301407205 : Int) * 1099511627776 = (964301407205 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082E0LogValue.hi) = q11EdgeS001G015082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G015082E0.a.lo = N3.frac (420640307307) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (420640307307 : Int) * 274877906944 = (420640307307 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G015082E0AtanValue.lo = q11EdgeS001G015082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G015082E0.a.hi = N3.frac (841280614615) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (841280614615 : Int) * 549755813888 = (841280614615 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G015082E0AtanValue.hi = q11EdgeS001G015082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G015082E0_exact : edge (q11EdgeS001G015082X) q11EdgeS001G015082Y = q11EdgeS001G015082E0 := by
  rw [q11EdgeS001G015082E0U_exact]
  exact q11EdgeS001G015082E0AtU_exact

end Li2Lean.P0.Q11Data
end
