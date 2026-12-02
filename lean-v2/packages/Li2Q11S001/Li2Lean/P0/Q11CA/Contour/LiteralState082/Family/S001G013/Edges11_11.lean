/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G013.Coordinates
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
def q11EdgeS001G013082F02U : Rat := ((383621953951105459109 : Rat) / 78256693740363205000)
def q11EdgeS001G013082F02LogArgument : Rat := ((147219757861376474505290596600941671073881 : Rat) / 6124110115173001632499805317872025000000)
def q11EdgeS001G013082F02AtanArgument : Rat := ((383621953951105459109 : Rat) / 7345359631250000000)
theorem q11EdgeS001G013082F02U_exact : q11EdgeS001G013082X + frequencyEdge 2 = q11EdgeS001G013082F02U := by
  have hBridge1 : q11EdgeS001G013082X = N3.frac (187980219600197446609) (78256693740363205000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187980219600197446609 : Int) * 2 + (5 : Int) * 78256693740363205000) * (78256693740363205000 : Int) = (383621953951105459109 : Int) * 78256693740363205000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G013082X + frequencyEdge 2) = N3.frac (383621953951105459109) (78256693740363205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G013082F02U = N3.frac (383621953951105459109) (78256693740363205000) := rfl
  have hInt9 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (383621953951105459109 : Int) * 78256693740363205000 = (383621953951105459109 : Int) * 78256693740363205000 := rfl
  have hBridge12 : (q11EdgeS001G013082X + frequencyEdge 2) = q11EdgeS001G013082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G013082F02LogArgument_exact : q11EdgeS001G013082F02U ^ 2 + q11EdgeS001G013082Y ^ 2 = q11EdgeS001G013082F02LogArgument := by
  have hBridge1 : q11EdgeS001G013082F02U = N3.frac (383621953951105459109) (78256693740363205000) := rfl
  have hInt2 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (383621953951105459109 : Int) * (383621953951105459109 : Int) * (6124110115173001632499805317872025000000 : Int) = (147165803553264077369314034100941671073881 : Int) * 78256693740363205000 * 78256693740363205000 := rfl
  have hBridge6 : (q11EdgeS001G013082F02U * q11EdgeS001G013082F02U) = N3.frac (147165803553264077369314034100941671073881) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F02U ^ 2) = (q11EdgeS001G013082F02U * q11EdgeS001G013082F02U) := pow_two q11EdgeS001G013082F02U
  have hBridge8 : (q11EdgeS001G013082F02U ^ 2) = N3.frac (147165803553264077369314034100941671073881) (6124110115173001632499805317872025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt10 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (244964404606920065299992212714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1469071926250000 : Int) * (1469071926250000 : Int) * (244964404606920065299992212714881 : Int) = (2158172324495885439062500000000 : Int) * 15651338748072641 * 15651338748072641 := rfl
  have hBridge14 : (q11EdgeS001G013082Y * q11EdgeS001G013082Y) = N3.frac (2158172324495885439062500000000) (244964404606920065299992212714881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G013082Y ^ 2) = (q11EdgeS001G013082Y * q11EdgeS001G013082Y) := pow_two q11EdgeS001G013082Y
  have hBridge16 : (q11EdgeS001G013082Y ^ 2) = N3.frac (2158172324495885439062500000000) (244964404606920065299992212714881) := hBridge15.trans hBridge14
  have hInt17 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244964404606920065299992212714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((147165803553264077369314034100941671073881 : Int) * 244964404606920065299992212714881 + (2158172324495885439062500000000 : Int) * 6124110115173001632499805317872025000000) * (6124110115173001632499805317872025000000 : Int) = (147219757861376474505290596600941671073881 : Int) * 6124110115173001632499805317872025000000 * 244964404606920065299992212714881 := rfl
  have hBridge21 : ((q11EdgeS001G013082F02U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = N3.frac (147219757861376474505290596600941671073881) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G013082F02LogArgument = N3.frac (147219757861376474505290596600941671073881) (6124110115173001632499805317872025000000) := rfl
  have hInt23 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147219757861376474505290596600941671073881 : Int) * 6124110115173001632499805317872025000000 = (147219757861376474505290596600941671073881 : Int) * 6124110115173001632499805317872025000000 := rfl
  have hBridge26 : ((q11EdgeS001G013082F02U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = q11EdgeS001G013082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G013082F02AtanArgument_exact : q11EdgeS001G013082F02U / q11EdgeS001G013082Y = q11EdgeS001G013082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G013082F02U = N3.frac (383621953951105459109) (78256693740363205000) := rfl
  have hBridge2 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1469071926250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (383621953951105459109 : Int) * 15651338748072641 * (7345359631250000000 : Int) = (383621953951105459109 : Int) * 78256693740363205000 * (1469071926250000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G013082F02U / q11EdgeS001G013082Y) = N3.frac (383621953951105459109) (7345359631250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G013082F02AtanArgument = N3.frac (383621953951105459109) (7345359631250000000) := rfl
  have hInt10 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (383621953951105459109 : Int) * 7345359631250000000 = (383621953951105459109 : Int) * 7345359631250000000 := rfl
  have hBridge13 : (q11EdgeS001G013082F02U / q11EdgeS001G013082Y) = q11EdgeS001G013082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G013082F02LogK : Int := 5
def q11EdgeS001G013082F02LogDown : Rat := ((206496628391 : Rat) / 274877906944)
def q11EdgeS001G013082F02LogUp : Rat := ((825986513565 : Rat) / 1099511627776)
def q11EdgeS001G013082F02LogY : Rat := ((-68381278553 : Rat) / 481374535335)
theorem q11EdgeS001G013082F02LogK_exact : logRed q11EdgeS001G013082F02LogArgument = q11EdgeS001G013082F02LogK := by
  have hBridge1 : q11EdgeS001G013082F02LogArgument = N3.frac (147219757861376474505290596600941671073881) (6124110115173001632499805317872025000000) := rfl
  have hInt2 : (6124110115173001632499805317872025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-948268905903575943238460497875521331479 : Int) * 147219757861376474505290596600941671073881 + (22795788463815552119030279547572855854436 : Int) * 6124110115173001632499805317872025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G013082F02LogArgument.num = (147219757861376474505290596600941671073881 : Int) ∧ q11EdgeS001G013082F02LogArgument.den = (6124110115173001632499805317872025000000 : Nat) := N3.canonical hInt2 (-948268905903575943238460497875521331479) (22795788463815552119030279547572855854436) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 147219757861376474505290596600941671073881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (147219757861376474505290596600941671073881 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 147219757861376474505290596600941671073881 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6124110115173001632499805317872025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6124110115173001632499805317872025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6124110115173001632499805317872025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97985761842768026119996885085952400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147219757861376474505290596600941671073881 : Int) * 1 * (97985761842768026119996885085952400000000 : Int) = (147219757861376474505290596600941671073881 : Int) * 6124110115173001632499805317872025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G013082F02LogArgument / pow2z (4 : Int)) = N3.frac (147219757861376474505290596600941671073881) (97985761842768026119996885085952400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (97985761842768026119996885085952400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97985761842768026119996885085952399999999 rfl
  have hInt41 : (4 : Int) * 97985761842768026119996885085952400000000 < (147219757861376474505290596600941671073881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49716226213057319035884249459015413221642 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G013082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G013082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G013082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 147219757861376474505290596600941671073881 : Int) - (Nat.log2 6124110115173001632499805317872025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G013082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G013082F02LogDown_exact : rdn (q11EdgeS001G013082F02LogArgument / pow2z q11EdgeS001G013082F02LogK) = q11EdgeS001G013082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G013082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G013082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F02LogArgument = N3.frac (147219757861376474505290596600941671073881) (6124110115173001632499805317872025000000) := rfl
  have hInt10 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195971523685536052239993770171904800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147219757861376474505290596600941671073881 : Int) * 1 * (195971523685536052239993770171904800000000 : Int) = (147219757861376474505290596600941671073881 : Int) * 6124110115173001632499805317872025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F02LogArgument / pow2z q11EdgeS001G013082F02LogK) = N3.frac (147219757861376474505290596600941671073881) (195971523685536052239993770171904800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195971523685536052239993770171904800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (825986513564 : Int) * 195971523685536052239993770171904800000000 ≤ (147219757861376474505290596600941671073881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109848359123601363236006759955765067718656 rfl
  have hInt18 : (147219757861376474505290596600941671073881 : Int) * 1099511627776 < ((825986513564 : Int)+1) * 195971523685536052239993770171904800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86123164561934689003987010216139732281343 rfl
  have hBridge19 : (rdn (q11EdgeS001G013082F02LogArgument / pow2z q11EdgeS001G013082F02LogK)) = N3.frac (825986513564) 1099511627776 := root129_rdn_cert (825986513564 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082F02LogDown = N3.frac (206496628391) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825986513564 : Int) * 274877906944 = (206496628391 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G013082F02LogArgument / pow2z q11EdgeS001G013082F02LogK)) = q11EdgeS001G013082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082F02LogUp_exact : rup (q11EdgeS001G013082F02LogArgument / pow2z q11EdgeS001G013082F02LogK) = q11EdgeS001G013082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G013082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G013082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F02LogArgument = N3.frac (147219757861376474505290596600941671073881) (6124110115173001632499805317872025000000) := rfl
  have hInt10 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195971523685536052239993770171904800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147219757861376474505290596600941671073881 : Int) * 1 * (195971523685536052239993770171904800000000 : Int) = (147219757861376474505290596600941671073881 : Int) * 6124110115173001632499805317872025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F02LogArgument / pow2z q11EdgeS001G013082F02LogK) = N3.frac (147219757861376474505290596600941671073881) (195971523685536052239993770171904800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195971523685536052239993770171904800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((825986513565 : Int)-1) * 195971523685536052239993770171904800000000 < (147219757861376474505290596600941671073881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109848359123601363236006759955765067718655 rfl
  have hInt18 : (147219757861376474505290596600941671073881 : Int) * 1099511627776 ≤ (825986513565 : Int) * 195971523685536052239993770171904800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86123164561934689003987010216139732281344 rfl
  have hBridge19 : (rup (q11EdgeS001G013082F02LogArgument / pow2z q11EdgeS001G013082F02LogK)) = N3.frac (825986513565) 1099511627776 := root129_rup_cert (825986513565 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082F02LogUp = N3.frac (825986513565) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825986513565 : Int) * 1099511627776 = (825986513565 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G013082F02LogArgument / pow2z q11EdgeS001G013082F02LogK)) = q11EdgeS001G013082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082F02LogY_exact : logCoordinate q11EdgeS001G013082F02LogDown = q11EdgeS001G013082F02LogY := by
  have hBridge1 : q11EdgeS001G013082F02LogDown = N3.frac (206496628391) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((206496628391 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-68381278553 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G013082F02LogDown - (1 : Rat)) = N3.frac (-68381278553) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((206496628391 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (481374535335 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G013082F02LogDown + (1 : Rat)) = N3.frac (481374535335) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-68381278553 : Int) * 274877906944 * (481374535335 : Int) = (-68381278553 : Int) * 274877906944 * (481374535335 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G013082F02LogDown - (1 : Rat)) / (q11EdgeS001G013082F02LogDown + (1 : Rat))) = N3.frac (-68381278553) (481374535335) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G013082F02LogDown = ((q11EdgeS001G013082F02LogDown - (1 : Rat)) / (q11EdgeS001G013082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G013082F02LogDown = N3.frac (-68381278553) (481374535335) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G013082F02LogY = N3.frac (-68381278553) (481374535335) := rfl
  have hInt23 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-68381278553 : Int) * 481374535335 = (-68381278553 : Int) * 481374535335 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G013082F02LogDown = q11EdgeS001G013082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G013082F02LogH0 : Rat := ((2466321488905496338514743518194493648285025885498786873915801328250153015708987878367045924110752971687381614082080108 : Rat) / 2449641633379214320598079009648151555325169650952190175787967041606693465832872711118872772997266980839734915166015625)
def q11EdgeS001G013082F02LogH1 : Rat := ((3567121081754327476049194633393016838249288286798146516405256143914667765256368386071530035987 : Rat) / 10571493077296339739772978961552233516018132100559434531727647293289175884105865213241022265625)
def q11EdgeS001G013082F02LogH2 : Rat := ((9257926191563544588229743242313204224618757723114132755784611996463968 : Rat) / 45621557194535192294323570602592556649668759228319020673507658530515625)
def q11EdgeS001G013082F02LogH3 : Rat := ((200022116617491468215424829392057543752645564189 : Rat) / 1378167233280335868898366011060097075287138399375)
def q11EdgeS001G013082F02LogH4 : Rat := ((95963698861768355524028 : Rat) / 849645291986286266394825)
def q11EdgeS001G013082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082F02LogP1 : Rat := ((4675999256542977773809 : Rat) / 231721443268987163562225)
def q11EdgeS001G013082F02LogP2 : Rat := ((21864969047190480869005665435058577566368481 : Rat) / 53694827270662436450585688742601184751446950625)
def q11EdgeS001G013082F02LogP3 : Rat := ((102240579008997909651398904202347724982094073686347042761964914129 : Rat) / 12442242871236870625724610164343424540818752516814278365502088690140625)
def q11EdgeS001G013082F02LogP4 : Rat := ((478076871434597804818745355771844327715977324461461163829972846961590123796330270247361 : Rat) / 2883134475626274474483539716786972777095854209243482145016631079987957059301599603611187890625)
def q11EdgeS001G013082F02LogP5 : Rat := ((2235487095398572103352815918644360028177183870479988608018655405444306168080710294356591097826047423537168049 : Rat) / 668084081830694814708567002631314060543228086623324593396718284074552763408965284850601665362890994774473158681640625)
def q11EdgeS001G013082F02LogP6 : Rat := ((10453135996095143985178386629321866672749542679832778904183794716643604229771265946042032421996031900184209255036843199614343828641 : Rat) / 154809407666844726349598787746443393128000963272409481810918575257949740182675000529490665461147948045015315365762492542923378544082275390625)
theorem q11EdgeS001G013082F02LogH6_exact : hsum (q11EdgeS001G013082F02LogY ^ 2) 6 0 = q11EdgeS001G013082F02LogH6 := by
  have hBridge1 : q11EdgeS001G013082F02LogY = N3.frac (-68381278553) (481374535335) := rfl
  have hInt2 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68381278553 : Int) * (-68381278553 : Int) * (231721443268987163562225 : Int) = (4675999256542977773809 : Int) * 481374535335 * 481374535335 := rfl
  have hBridge6 : (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) = N3.frac (4675999256542977773809) (231721443268987163562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F02LogY ^ 2) = (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) := pow_two q11EdgeS001G013082F02LogY
  have hBridge8 : (q11EdgeS001G013082F02LogY ^ 2) = N3.frac (4675999256542977773809) (231721443268987163562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G013082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G013082F02LogH5_exact : hsum (q11EdgeS001G013082F02LogY ^ 2) 5 1 = q11EdgeS001G013082F02LogH5 := by
  have hBridge1 : q11EdgeS001G013082F02LogY = N3.frac (-68381278553) (481374535335) := rfl
  have hInt2 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68381278553 : Int) * (-68381278553 : Int) * (231721443268987163562225 : Int) = (4675999256542977773809 : Int) * 481374535335 * 481374535335 := rfl
  have hBridge6 : (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) = N3.frac (4675999256542977773809) (231721443268987163562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F02LogY ^ 2) = (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) := pow_two q11EdgeS001G013082F02LogY
  have hBridge8 : (q11EdgeS001G013082F02LogY ^ 2) = N3.frac (4675999256542977773809) (231721443268987163562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4675999256542977773809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 231721443268987163562225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G013082F02LogY ^ 2) * q11EdgeS001G013082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082F02LogY ^ 2) * q11EdgeS001G013082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082F02LogY ^ 2) * q11EdgeS001G013082F02LogH6)) = q11EdgeS001G013082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F02LogY ^ 2) 5 0 q11EdgeS001G013082F02LogH6 q11EdgeS001G013082F02LogH5 q11EdgeS001G013082F02LogH6_exact hBridge32
theorem q11EdgeS001G013082F02LogH4_exact : hsum (q11EdgeS001G013082F02LogY ^ 2) 4 2 = q11EdgeS001G013082F02LogH4 := by
  have hBridge1 : q11EdgeS001G013082F02LogY = N3.frac (-68381278553) (481374535335) := rfl
  have hInt2 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68381278553 : Int) * (-68381278553 : Int) * (231721443268987163562225 : Int) = (4675999256542977773809 : Int) * 481374535335 * 481374535335 := rfl
  have hBridge6 : (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) = N3.frac (4675999256542977773809) (231721443268987163562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F02LogY ^ 2) = (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) := pow_two q11EdgeS001G013082F02LogY
  have hBridge8 : (q11EdgeS001G013082F02LogY ^ 2) = N3.frac (4675999256542977773809) (231721443268987163562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F02LogH4 = N3.frac (95963698861768355524028) (849645291986286266394825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2548935875958858799184475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4675999256542977773809 : Int) * (1 : Int) * (2548935875958858799184475 : Int) = (4675999256542977773809 : Int) * 231721443268987163562225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G013082F02LogY ^ 2) * q11EdgeS001G013082F02LogH5) = N3.frac (4675999256542977773809) (2548935875958858799184475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2548935875958858799184475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (849645291986286266394825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2548935875958858799184475 + (4675999256542977773809 : Int) * 9) * (849645291986286266394825 : Int) = (95963698861768355524028 : Int) * 9 * 2548935875958858799184475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082F02LogY ^ 2) * q11EdgeS001G013082F02LogH5)) = N3.frac (95963698861768355524028) (849645291986286266394825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (849645291986286266394825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (849645291986286266394825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (95963698861768355524028 : Int) * 849645291986286266394825 = (95963698861768355524028 : Int) * 849645291986286266394825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082F02LogY ^ 2) * q11EdgeS001G013082F02LogH5)) = q11EdgeS001G013082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F02LogY ^ 2) 4 1 q11EdgeS001G013082F02LogH5 q11EdgeS001G013082F02LogH4 q11EdgeS001G013082F02LogH5_exact hBridge32
theorem q11EdgeS001G013082F02LogH3_exact : hsum (q11EdgeS001G013082F02LogY ^ 2) 3 3 = q11EdgeS001G013082F02LogH3 := by
  have hBridge1 : q11EdgeS001G013082F02LogY = N3.frac (-68381278553) (481374535335) := rfl
  have hInt2 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68381278553 : Int) * (-68381278553 : Int) * (231721443268987163562225 : Int) = (4675999256542977773809 : Int) * 481374535335 * 481374535335 := rfl
  have hBridge6 : (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) = N3.frac (4675999256542977773809) (231721443268987163562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F02LogY ^ 2) = (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) := pow_two q11EdgeS001G013082F02LogY
  have hBridge8 : (q11EdgeS001G013082F02LogY ^ 2) = N3.frac (4675999256542977773809) (231721443268987163562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F02LogH3 = N3.frac (200022116617491468215424829392057543752645564189) (1378167233280335868898366011060097075287138399375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F02LogH4 = N3.frac (95963698861768355524028) (849645291986286266394825) := rfl
  have hInt19 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (849645291986286266394825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (196881033325762266985480858722871010755305485625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4675999256542977773809 : Int) * (95963698861768355524028 : Int) * (196881033325762266985480858722871010755305485625 : Int) = (448726184532743032849138667026647571048582652 : Int) * 231721443268987163562225 * 849645291986286266394825 := rfl
  have hBridge23 : ((q11EdgeS001G013082F02LogY ^ 2) * q11EdgeS001G013082F02LogH4) = N3.frac (448726184532743032849138667026647571048582652) (196881033325762266985480858722871010755305485625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (196881033325762266985480858722871010755305485625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1378167233280335868898366011060097075287138399375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 196881033325762266985480858722871010755305485625 + (448726184532743032849138667026647571048582652 : Int) * 7) * (1378167233280335868898366011060097075287138399375 : Int) = (200022116617491468215424829392057543752645564189 : Int) * 7 * 196881033325762266985480858722871010755305485625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082F02LogY ^ 2) * q11EdgeS001G013082F02LogH4)) = N3.frac (200022116617491468215424829392057543752645564189) (1378167233280335868898366011060097075287138399375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1378167233280335868898366011060097075287138399375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1378167233280335868898366011060097075287138399375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (200022116617491468215424829392057543752645564189 : Int) * 1378167233280335868898366011060097075287138399375 = (200022116617491468215424829392057543752645564189 : Int) * 1378167233280335868898366011060097075287138399375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082F02LogY ^ 2) * q11EdgeS001G013082F02LogH4)) = q11EdgeS001G013082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F02LogY ^ 2) 3 2 q11EdgeS001G013082F02LogH4 q11EdgeS001G013082F02LogH3 q11EdgeS001G013082F02LogH4_exact hBridge32
theorem q11EdgeS001G013082F02LogH2_exact : hsum (q11EdgeS001G013082F02LogY ^ 2) 2 4 = q11EdgeS001G013082F02LogH2 := by
  have hBridge1 : q11EdgeS001G013082F02LogY = N3.frac (-68381278553) (481374535335) := rfl
  have hInt2 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68381278553 : Int) * (-68381278553 : Int) * (231721443268987163562225 : Int) = (4675999256542977773809 : Int) * 481374535335 * 481374535335 := rfl
  have hBridge6 : (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) = N3.frac (4675999256542977773809) (231721443268987163562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F02LogY ^ 2) = (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) := pow_two q11EdgeS001G013082F02LogY
  have hBridge8 : (q11EdgeS001G013082F02LogY ^ 2) = N3.frac (4675999256542977773809) (231721443268987163562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F02LogH2 = N3.frac (9257926191563544588229743242313204224618757723114132755784611996463968) (45621557194535192294323570602592556649668759228319020673507658530515625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F02LogH3 = N3.frac (200022116617491468215424829392057543752645564189) (1378167233280335868898366011060097075287138399375) := rfl
  have hInt19 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1378167233280335868898366011060097075287138399375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45621557194535192294323570602592556649668759228319020673507658530515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4675999256542977773809 : Int) * (200022116617491468215424829392057543752645564189 : Int) * (45621557194535192294323570602592556649668759228319020673507658530515625 : Int) = (133614752656506129365029121794692894685005877450328621083080290360843 : Int) * 231721443268987163562225 * 1378167233280335868898366011060097075287138399375 := rfl
  have hBridge23 : ((q11EdgeS001G013082F02LogY ^ 2) * q11EdgeS001G013082F02LogH3) = N3.frac (133614752656506129365029121794692894685005877450328621083080290360843) (45621557194535192294323570602592556649668759228319020673507658530515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45621557194535192294323570602592556649668759228319020673507658530515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45621557194535192294323570602592556649668759228319020673507658530515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45621557194535192294323570602592556649668759228319020673507658530515625 + (133614752656506129365029121794692894685005877450328621083080290360843 : Int) * 5) * (45621557194535192294323570602592556649668759228319020673507658530515625 : Int) = (9257926191563544588229743242313204224618757723114132755784611996463968 : Int) * 5 * 45621557194535192294323570602592556649668759228319020673507658530515625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082F02LogY ^ 2) * q11EdgeS001G013082F02LogH3)) = N3.frac (9257926191563544588229743242313204224618757723114132755784611996463968) (45621557194535192294323570602592556649668759228319020673507658530515625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45621557194535192294323570602592556649668759228319020673507658530515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45621557194535192294323570602592556649668759228319020673507658530515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9257926191563544588229743242313204224618757723114132755784611996463968 : Int) * 45621557194535192294323570602592556649668759228319020673507658530515625 = (9257926191563544588229743242313204224618757723114132755784611996463968 : Int) * 45621557194535192294323570602592556649668759228319020673507658530515625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082F02LogY ^ 2) * q11EdgeS001G013082F02LogH3)) = q11EdgeS001G013082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F02LogY ^ 2) 2 3 q11EdgeS001G013082F02LogH3 q11EdgeS001G013082F02LogH2 q11EdgeS001G013082F02LogH3_exact hBridge32
theorem q11EdgeS001G013082F02LogH1_exact : hsum (q11EdgeS001G013082F02LogY ^ 2) 1 5 = q11EdgeS001G013082F02LogH1 := by
  have hBridge1 : q11EdgeS001G013082F02LogY = N3.frac (-68381278553) (481374535335) := rfl
  have hInt2 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68381278553 : Int) * (-68381278553 : Int) * (231721443268987163562225 : Int) = (4675999256542977773809 : Int) * 481374535335 * 481374535335 := rfl
  have hBridge6 : (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) = N3.frac (4675999256542977773809) (231721443268987163562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F02LogY ^ 2) = (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) := pow_two q11EdgeS001G013082F02LogY
  have hBridge8 : (q11EdgeS001G013082F02LogY ^ 2) = N3.frac (4675999256542977773809) (231721443268987163562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F02LogH1 = N3.frac (3567121081754327476049194633393016838249288286798146516405256143914667765256368386071530035987) (10571493077296339739772978961552233516018132100559434531727647293289175884105865213241022265625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F02LogH2 = N3.frac (9257926191563544588229743242313204224618757723114132755784611996463968) (45621557194535192294323570602592556649668759228319020673507658530515625) := rfl
  have hInt19 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45621557194535192294323570602592556649668759228319020673507658530515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10571493077296339739772978961552233516018132100559434531727647293289175884105865213241022265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4675999256542977773809 : Int) * (9257926191563544588229743242313204224618757723114132755784611996463968 : Int) * (10571493077296339739772978961552233516018132100559434531727647293289175884105865213241022265625 : Int) = (43290055988880896124868312875605666243244253278335005829373712818275803887746648324522614112 : Int) * 231721443268987163562225 * 45621557194535192294323570602592556649668759228319020673507658530515625 := rfl
  have hBridge23 : ((q11EdgeS001G013082F02LogY ^ 2) * q11EdgeS001G013082F02LogH2) = N3.frac (43290055988880896124868312875605666243244253278335005829373712818275803887746648324522614112) (10571493077296339739772978961552233516018132100559434531727647293289175884105865213241022265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10571493077296339739772978961552233516018132100559434531727647293289175884105865213241022265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10571493077296339739772978961552233516018132100559434531727647293289175884105865213241022265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10571493077296339739772978961552233516018132100559434531727647293289175884105865213241022265625 + (43290055988880896124868312875605666243244253278335005829373712818275803887746648324522614112 : Int) * 3) * (10571493077296339739772978961552233516018132100559434531727647293289175884105865213241022265625 : Int) = (3567121081754327476049194633393016838249288286798146516405256143914667765256368386071530035987 : Int) * 3 * 10571493077296339739772978961552233516018132100559434531727647293289175884105865213241022265625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082F02LogY ^ 2) * q11EdgeS001G013082F02LogH2)) = N3.frac (3567121081754327476049194633393016838249288286798146516405256143914667765256368386071530035987) (10571493077296339739772978961552233516018132100559434531727647293289175884105865213241022265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10571493077296339739772978961552233516018132100559434531727647293289175884105865213241022265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10571493077296339739772978961552233516018132100559434531727647293289175884105865213241022265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3567121081754327476049194633393016838249288286798146516405256143914667765256368386071530035987 : Int) * 10571493077296339739772978961552233516018132100559434531727647293289175884105865213241022265625 = (3567121081754327476049194633393016838249288286798146516405256143914667765256368386071530035987 : Int) * 10571493077296339739772978961552233516018132100559434531727647293289175884105865213241022265625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082F02LogY ^ 2) * q11EdgeS001G013082F02LogH2)) = q11EdgeS001G013082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F02LogY ^ 2) 1 4 q11EdgeS001G013082F02LogH2 q11EdgeS001G013082F02LogH1 q11EdgeS001G013082F02LogH2_exact hBridge32
theorem q11EdgeS001G013082F02LogH0_exact : hsum (q11EdgeS001G013082F02LogY ^ 2) 0 6 = q11EdgeS001G013082F02LogH0 := by
  have hBridge1 : q11EdgeS001G013082F02LogY = N3.frac (-68381278553) (481374535335) := rfl
  have hInt2 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68381278553 : Int) * (-68381278553 : Int) * (231721443268987163562225 : Int) = (4675999256542977773809 : Int) * 481374535335 * 481374535335 := rfl
  have hBridge6 : (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) = N3.frac (4675999256542977773809) (231721443268987163562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F02LogY ^ 2) = (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) := pow_two q11EdgeS001G013082F02LogY
  have hBridge8 : (q11EdgeS001G013082F02LogY ^ 2) = N3.frac (4675999256542977773809) (231721443268987163562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F02LogH0 = N3.frac (2466321488905496338514743518194493648285025885498786873915801328250153015708987878367045924110752971687381614082080108) (2449641633379214320598079009648151555325169650952190175787967041606693465832872711118872772997266980839734915166015625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F02LogH1 = N3.frac (3567121081754327476049194633393016838249288286798146516405256143914667765256368386071530035987) (10571493077296339739772978961552233516018132100559434531727647293289175884105865213241022265625) := rfl
  have hInt19 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10571493077296339739772978961552233516018132100559434531727647293289175884105865213241022265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2449641633379214320598079009648151555325169650952190175787967041606693465832872711118872772997266980839734915166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4675999256542977773809 : Int) * (3567121081754327476049194633393016838249288286798146516405256143914667765256368386071530035987 : Int) * (2449641633379214320598079009648151555325169650952190175787967041606693465832872711118872772997266980839734915166015625 : Int) = (16679855526282017916664508546342092959856234546596698127834286643459549876115167248173151113485990847646698916064483 : Int) * 231721443268987163562225 * 10571493077296339739772978961552233516018132100559434531727647293289175884105865213241022265625 := rfl
  have hBridge23 : ((q11EdgeS001G013082F02LogY ^ 2) * q11EdgeS001G013082F02LogH1) = N3.frac (16679855526282017916664508546342092959856234546596698127834286643459549876115167248173151113485990847646698916064483) (2449641633379214320598079009648151555325169650952190175787967041606693465832872711118872772997266980839734915166015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2449641633379214320598079009648151555325169650952190175787967041606693465832872711118872772997266980839734915166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2449641633379214320598079009648151555325169650952190175787967041606693465832872711118872772997266980839734915166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2449641633379214320598079009648151555325169650952190175787967041606693465832872711118872772997266980839734915166015625 + (16679855526282017916664508546342092959856234546596698127834286643459549876115167248173151113485990847646698916064483 : Int) * 1) * (2449641633379214320598079009648151555325169650952190175787967041606693465832872711118872772997266980839734915166015625 : Int) = (2466321488905496338514743518194493648285025885498786873915801328250153015708987878367045924110752971687381614082080108 : Int) * 1 * 2449641633379214320598079009648151555325169650952190175787967041606693465832872711118872772997266980839734915166015625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082F02LogY ^ 2) * q11EdgeS001G013082F02LogH1)) = N3.frac (2466321488905496338514743518194493648285025885498786873915801328250153015708987878367045924110752971687381614082080108) (2449641633379214320598079009648151555325169650952190175787967041606693465832872711118872772997266980839734915166015625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2449641633379214320598079009648151555325169650952190175787967041606693465832872711118872772997266980839734915166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2449641633379214320598079009648151555325169650952190175787967041606693465832872711118872772997266980839734915166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2466321488905496338514743518194493648285025885498786873915801328250153015708987878367045924110752971687381614082080108 : Int) * 2449641633379214320598079009648151555325169650952190175787967041606693465832872711118872772997266980839734915166015625 = (2466321488905496338514743518194493648285025885498786873915801328250153015708987878367045924110752971687381614082080108 : Int) * 2449641633379214320598079009648151555325169650952190175787967041606693465832872711118872772997266980839734915166015625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082F02LogY ^ 2) * q11EdgeS001G013082F02LogH1)) = q11EdgeS001G013082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F02LogY ^ 2) 0 5 q11EdgeS001G013082F02LogH1 q11EdgeS001G013082F02LogH0 q11EdgeS001G013082F02LogH1_exact hBridge32
theorem q11EdgeS001G013082F02LogP0_exact : (q11EdgeS001G013082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G013082F02LogP0 := by
  have hBridge1 : q11EdgeS001G013082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G013082F02LogP1_exact : (q11EdgeS001G013082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G013082F02LogP1 := by
  have hBridge1 : q11EdgeS001G013082F02LogP1 = N3.frac (4675999256542977773809) (231721443268987163562225) := rfl
  have hBridge2 : q11EdgeS001G013082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082F02LogY = N3.frac (-68381278553) (481374535335) := rfl
  have hInt4 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68381278553 : Int) * (-68381278553 : Int) * (231721443268987163562225 : Int) = (4675999256542977773809 : Int) * 481374535335 * 481374535335 := rfl
  have hBridge8 : (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) = N3.frac (4675999256542977773809) (231721443268987163562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F02LogY ^ 2) = (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) := pow_two q11EdgeS001G013082F02LogY
  have hBridge10 : (q11EdgeS001G013082F02LogY ^ 2) = N3.frac (4675999256542977773809) (231721443268987163562225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4675999256542977773809 : Int) * (231721443268987163562225 : Int) = (4675999256542977773809 : Int) * 1 * 231721443268987163562225 := rfl
  have hBridge15 : (q11EdgeS001G013082F02LogP0 * (q11EdgeS001G013082F02LogY ^ 2)) = N3.frac (4675999256542977773809) (231721443268987163562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4675999256542977773809 : Int) * 231721443268987163562225 = (4675999256542977773809 : Int) * 231721443268987163562225 := rfl
  have hBridge19 : (q11EdgeS001G013082F02LogP0 * (q11EdgeS001G013082F02LogY ^ 2)) = q11EdgeS001G013082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F02LogY ^ 2) 0 q11EdgeS001G013082F02LogP0 q11EdgeS001G013082F02LogP1 q11EdgeS001G013082F02LogP0_exact hBridge19
theorem q11EdgeS001G013082F02LogP2_exact : (q11EdgeS001G013082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G013082F02LogP2 := by
  have hBridge1 : q11EdgeS001G013082F02LogP2 = N3.frac (21864969047190480869005665435058577566368481) (53694827270662436450585688742601184751446950625) := rfl
  have hBridge2 : q11EdgeS001G013082F02LogP1 = N3.frac (4675999256542977773809) (231721443268987163562225) := rfl
  have hBridge3 : q11EdgeS001G013082F02LogY = N3.frac (-68381278553) (481374535335) := rfl
  have hInt4 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68381278553 : Int) * (-68381278553 : Int) * (231721443268987163562225 : Int) = (4675999256542977773809 : Int) * 481374535335 * 481374535335 := rfl
  have hBridge8 : (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) = N3.frac (4675999256542977773809) (231721443268987163562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F02LogY ^ 2) = (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) := pow_two q11EdgeS001G013082F02LogY
  have hBridge10 : (q11EdgeS001G013082F02LogY ^ 2) = N3.frac (4675999256542977773809) (231721443268987163562225) := hBridge9.trans hBridge8
  have hInt11 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53694827270662436450585688742601184751446950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4675999256542977773809 : Int) * (4675999256542977773809 : Int) * (53694827270662436450585688742601184751446950625 : Int) = (21864969047190480869005665435058577566368481 : Int) * 231721443268987163562225 * 231721443268987163562225 := rfl
  have hBridge15 : (q11EdgeS001G013082F02LogP1 * (q11EdgeS001G013082F02LogY ^ 2)) = N3.frac (21864969047190480869005665435058577566368481) (53694827270662436450585688742601184751446950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53694827270662436450585688742601184751446950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53694827270662436450585688742601184751446950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21864969047190480869005665435058577566368481 : Int) * 53694827270662436450585688742601184751446950625 = (21864969047190480869005665435058577566368481 : Int) * 53694827270662436450585688742601184751446950625 := rfl
  have hBridge19 : (q11EdgeS001G013082F02LogP1 * (q11EdgeS001G013082F02LogY ^ 2)) = q11EdgeS001G013082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F02LogY ^ 2) 1 q11EdgeS001G013082F02LogP1 q11EdgeS001G013082F02LogP2 q11EdgeS001G013082F02LogP1_exact hBridge19
theorem q11EdgeS001G013082F02LogP3_exact : (q11EdgeS001G013082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G013082F02LogP3 := by
  have hBridge1 : q11EdgeS001G013082F02LogP3 = N3.frac (102240579008997909651398904202347724982094073686347042761964914129) (12442242871236870625724610164343424540818752516814278365502088690140625) := rfl
  have hBridge2 : q11EdgeS001G013082F02LogP2 = N3.frac (21864969047190480869005665435058577566368481) (53694827270662436450585688742601184751446950625) := rfl
  have hBridge3 : q11EdgeS001G013082F02LogY = N3.frac (-68381278553) (481374535335) := rfl
  have hInt4 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68381278553 : Int) * (-68381278553 : Int) * (231721443268987163562225 : Int) = (4675999256542977773809 : Int) * 481374535335 * 481374535335 := rfl
  have hBridge8 : (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) = N3.frac (4675999256542977773809) (231721443268987163562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F02LogY ^ 2) = (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) := pow_two q11EdgeS001G013082F02LogY
  have hBridge10 : (q11EdgeS001G013082F02LogY ^ 2) = N3.frac (4675999256542977773809) (231721443268987163562225) := hBridge9.trans hBridge8
  have hInt11 : (53694827270662436450585688742601184751446950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12442242871236870625724610164343424540818752516814278365502088690140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21864969047190480869005665435058577566368481 : Int) * (4675999256542977773809 : Int) * (12442242871236870625724610164343424540818752516814278365502088690140625 : Int) = (102240579008997909651398904202347724982094073686347042761964914129 : Int) * 53694827270662436450585688742601184751446950625 * 231721443268987163562225 := rfl
  have hBridge15 : (q11EdgeS001G013082F02LogP2 * (q11EdgeS001G013082F02LogY ^ 2)) = N3.frac (102240579008997909651398904202347724982094073686347042761964914129) (12442242871236870625724610164343424540818752516814278365502088690140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12442242871236870625724610164343424540818752516814278365502088690140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12442242871236870625724610164343424540818752516814278365502088690140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102240579008997909651398904202347724982094073686347042761964914129 : Int) * 12442242871236870625724610164343424540818752516814278365502088690140625 = (102240579008997909651398904202347724982094073686347042761964914129 : Int) * 12442242871236870625724610164343424540818752516814278365502088690140625 := rfl
  have hBridge19 : (q11EdgeS001G013082F02LogP2 * (q11EdgeS001G013082F02LogY ^ 2)) = q11EdgeS001G013082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F02LogY ^ 2) 2 q11EdgeS001G013082F02LogP2 q11EdgeS001G013082F02LogP3 q11EdgeS001G013082F02LogP2_exact hBridge19
theorem q11EdgeS001G013082F02LogP4_exact : (q11EdgeS001G013082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G013082F02LogP4 := by
  have hBridge1 : q11EdgeS001G013082F02LogP4 = N3.frac (478076871434597804818745355771844327715977324461461163829972846961590123796330270247361) (2883134475626274474483539716786972777095854209243482145016631079987957059301599603611187890625) := rfl
  have hBridge2 : q11EdgeS001G013082F02LogP3 = N3.frac (102240579008997909651398904202347724982094073686347042761964914129) (12442242871236870625724610164343424540818752516814278365502088690140625) := rfl
  have hBridge3 : q11EdgeS001G013082F02LogY = N3.frac (-68381278553) (481374535335) := rfl
  have hInt4 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68381278553 : Int) * (-68381278553 : Int) * (231721443268987163562225 : Int) = (4675999256542977773809 : Int) * 481374535335 * 481374535335 := rfl
  have hBridge8 : (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) = N3.frac (4675999256542977773809) (231721443268987163562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F02LogY ^ 2) = (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) := pow_two q11EdgeS001G013082F02LogY
  have hBridge10 : (q11EdgeS001G013082F02LogY ^ 2) = N3.frac (4675999256542977773809) (231721443268987163562225) := hBridge9.trans hBridge8
  have hInt11 : (12442242871236870625724610164343424540818752516814278365502088690140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2883134475626274474483539716786972777095854209243482145016631079987957059301599603611187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102240579008997909651398904202347724982094073686347042761964914129 : Int) * (4675999256542977773809 : Int) * (2883134475626274474483539716786972777095854209243482145016631079987957059301599603611187890625 : Int) = (478076871434597804818745355771844327715977324461461163829972846961590123796330270247361 : Int) * 12442242871236870625724610164343424540818752516814278365502088690140625 * 231721443268987163562225 := rfl
  have hBridge15 : (q11EdgeS001G013082F02LogP3 * (q11EdgeS001G013082F02LogY ^ 2)) = N3.frac (478076871434597804818745355771844327715977324461461163829972846961590123796330270247361) (2883134475626274474483539716786972777095854209243482145016631079987957059301599603611187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2883134475626274474483539716786972777095854209243482145016631079987957059301599603611187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2883134475626274474483539716786972777095854209243482145016631079987957059301599603611187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (478076871434597804818745355771844327715977324461461163829972846961590123796330270247361 : Int) * 2883134475626274474483539716786972777095854209243482145016631079987957059301599603611187890625 = (478076871434597804818745355771844327715977324461461163829972846961590123796330270247361 : Int) * 2883134475626274474483539716786972777095854209243482145016631079987957059301599603611187890625 := rfl
  have hBridge19 : (q11EdgeS001G013082F02LogP3 * (q11EdgeS001G013082F02LogY ^ 2)) = q11EdgeS001G013082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F02LogY ^ 2) 3 q11EdgeS001G013082F02LogP3 q11EdgeS001G013082F02LogP4 q11EdgeS001G013082F02LogP3_exact hBridge19
theorem q11EdgeS001G013082F02LogP5_exact : (q11EdgeS001G013082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G013082F02LogP5 := by
  have hBridge1 : q11EdgeS001G013082F02LogP5 = N3.frac (2235487095398572103352815918644360028177183870479988608018655405444306168080710294356591097826047423537168049) (668084081830694814708567002631314060543228086623324593396718284074552763408965284850601665362890994774473158681640625) := rfl
  have hBridge2 : q11EdgeS001G013082F02LogP4 = N3.frac (478076871434597804818745355771844327715977324461461163829972846961590123796330270247361) (2883134475626274474483539716786972777095854209243482145016631079987957059301599603611187890625) := rfl
  have hBridge3 : q11EdgeS001G013082F02LogY = N3.frac (-68381278553) (481374535335) := rfl
  have hInt4 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68381278553 : Int) * (-68381278553 : Int) * (231721443268987163562225 : Int) = (4675999256542977773809 : Int) * 481374535335 * 481374535335 := rfl
  have hBridge8 : (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) = N3.frac (4675999256542977773809) (231721443268987163562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F02LogY ^ 2) = (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) := pow_two q11EdgeS001G013082F02LogY
  have hBridge10 : (q11EdgeS001G013082F02LogY ^ 2) = N3.frac (4675999256542977773809) (231721443268987163562225) := hBridge9.trans hBridge8
  have hInt11 : (2883134475626274474483539716786972777095854209243482145016631079987957059301599603611187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (668084081830694814708567002631314060543228086623324593396718284074552763408965284850601665362890994774473158681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (478076871434597804818745355771844327715977324461461163829972846961590123796330270247361 : Int) * (4675999256542977773809 : Int) * (668084081830694814708567002631314060543228086623324593396718284074552763408965284850601665362890994774473158681640625 : Int) = (2235487095398572103352815918644360028177183870479988608018655405444306168080710294356591097826047423537168049 : Int) * 2883134475626274474483539716786972777095854209243482145016631079987957059301599603611187890625 * 231721443268987163562225 := rfl
  have hBridge15 : (q11EdgeS001G013082F02LogP4 * (q11EdgeS001G013082F02LogY ^ 2)) = N3.frac (2235487095398572103352815918644360028177183870479988608018655405444306168080710294356591097826047423537168049) (668084081830694814708567002631314060543228086623324593396718284074552763408965284850601665362890994774473158681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (668084081830694814708567002631314060543228086623324593396718284074552763408965284850601665362890994774473158681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (668084081830694814708567002631314060543228086623324593396718284074552763408965284850601665362890994774473158681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2235487095398572103352815918644360028177183870479988608018655405444306168080710294356591097826047423537168049 : Int) * 668084081830694814708567002631314060543228086623324593396718284074552763408965284850601665362890994774473158681640625 = (2235487095398572103352815918644360028177183870479988608018655405444306168080710294356591097826047423537168049 : Int) * 668084081830694814708567002631314060543228086623324593396718284074552763408965284850601665362890994774473158681640625 := rfl
  have hBridge19 : (q11EdgeS001G013082F02LogP4 * (q11EdgeS001G013082F02LogY ^ 2)) = q11EdgeS001G013082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F02LogY ^ 2) 4 q11EdgeS001G013082F02LogP4 q11EdgeS001G013082F02LogP5 q11EdgeS001G013082F02LogP4_exact hBridge19
theorem q11EdgeS001G013082F02LogP6_exact : (q11EdgeS001G013082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G013082F02LogP6 := by
  have hBridge1 : q11EdgeS001G013082F02LogP6 = N3.frac (10453135996095143985178386629321866672749542679832778904183794716643604229771265946042032421996031900184209255036843199614343828641) (154809407666844726349598787746443393128000963272409481810918575257949740182675000529490665461147948045015315365762492542923378544082275390625) := rfl
  have hBridge2 : q11EdgeS001G013082F02LogP5 = N3.frac (2235487095398572103352815918644360028177183870479988608018655405444306168080710294356591097826047423537168049) (668084081830694814708567002631314060543228086623324593396718284074552763408965284850601665362890994774473158681640625) := rfl
  have hBridge3 : q11EdgeS001G013082F02LogY = N3.frac (-68381278553) (481374535335) := rfl
  have hInt4 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68381278553 : Int) * (-68381278553 : Int) * (231721443268987163562225 : Int) = (4675999256542977773809 : Int) * 481374535335 * 481374535335 := rfl
  have hBridge8 : (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) = N3.frac (4675999256542977773809) (231721443268987163562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F02LogY ^ 2) = (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) := pow_two q11EdgeS001G013082F02LogY
  have hBridge10 : (q11EdgeS001G013082F02LogY ^ 2) = N3.frac (4675999256542977773809) (231721443268987163562225) := hBridge9.trans hBridge8
  have hInt11 : (668084081830694814708567002631314060543228086623324593396718284074552763408965284850601665362890994774473158681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (154809407666844726349598787746443393128000963272409481810918575257949740182675000529490665461147948045015315365762492542923378544082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2235487095398572103352815918644360028177183870479988608018655405444306168080710294356591097826047423537168049 : Int) * (4675999256542977773809 : Int) * (154809407666844726349598787746443393128000963272409481810918575257949740182675000529490665461147948045015315365762492542923378544082275390625 : Int) = (10453135996095143985178386629321866672749542679832778904183794716643604229771265946042032421996031900184209255036843199614343828641 : Int) * 668084081830694814708567002631314060543228086623324593396718284074552763408965284850601665362890994774473158681640625 * 231721443268987163562225 := rfl
  have hBridge15 : (q11EdgeS001G013082F02LogP5 * (q11EdgeS001G013082F02LogY ^ 2)) = N3.frac (10453135996095143985178386629321866672749542679832778904183794716643604229771265946042032421996031900184209255036843199614343828641) (154809407666844726349598787746443393128000963272409481810918575257949740182675000529490665461147948045015315365762492542923378544082275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (154809407666844726349598787746443393128000963272409481810918575257949740182675000529490665461147948045015315365762492542923378544082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (154809407666844726349598787746443393128000963272409481810918575257949740182675000529490665461147948045015315365762492542923378544082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10453135996095143985178386629321866672749542679832778904183794716643604229771265946042032421996031900184209255036843199614343828641 : Int) * 154809407666844726349598787746443393128000963272409481810918575257949740182675000529490665461147948045015315365762492542923378544082275390625 = (10453135996095143985178386629321866672749542679832778904183794716643604229771265946042032421996031900184209255036843199614343828641 : Int) * 154809407666844726349598787746443393128000963272409481810918575257949740182675000529490665461147948045015315365762492542923378544082275390625 := rfl
  have hBridge19 : (q11EdgeS001G013082F02LogP5 * (q11EdgeS001G013082F02LogY ^ 2)) = q11EdgeS001G013082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F02LogY ^ 2) 5 q11EdgeS001G013082F02LogP5 q11EdgeS001G013082F02LogP6 q11EdgeS001G013082F02LogP5_exact hBridge19
def q11EdgeS001G013082F02LogPositive : QI := ⟨((54626709155 : Rat) / 17179869184), ((1748054692983 : Rat) / 549755813888)⟩
theorem q11EdgeS001G013082F02LogPositive_exact : logPos q11EdgeS001G013082F02LogArgument q11EdgeS001G013082F02LogK = q11EdgeS001G013082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G013082F02LogArgument q11EdgeS001G013082F02LogK q11EdgeS001G013082F02LogDown q11EdgeS001G013082F02LogUp q11EdgeS001G013082F02LogY q11EdgeS001G013082F02LogH0 q11EdgeS001G013082F02LogP6 q11EdgeS001G013082F02LogPositive
    q11EdgeS001G013082F02LogDown_exact q11EdgeS001G013082F02LogUp_exact q11EdgeS001G013082F02LogY_exact q11EdgeS001G013082F02LogH0_exact q11EdgeS001G013082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F02LogDown = N3.frac (206496628391) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G013082F02LogUp = N3.frac (825986513565) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G013082F02LogY = N3.frac (-68381278553) (481374535335) := rfl
  have hBridge7 : q11EdgeS001G013082F02LogH0 = N3.frac (2466321488905496338514743518194493648285025885498786873915801328250153015708987878367045924110752971687381614082080108) (2449641633379214320598079009648151555325169650952190175787967041606693465832872711118872772997266980839734915166015625) := rfl
  have hBridge8 : q11EdgeS001G013082F02LogP6 = N3.frac (10453135996095143985178386629321866672749542679832778904183794716643604229771265946042032421996031900184209255036843199614343828641) (154809407666844726349598787746443393128000963272409481810918575257949740182675000529490665461147948045015315365762492542923378544082275390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (206496628391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206496628390 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G013082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (481374535335 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481374535334 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-68381278553 : Int) * 1 < (0 : Int) * 481374535335 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68381278552 rfl
  have hBridge16 : q11EdgeS001G013082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G013082F02LogY) = N3.frac (68381278553) (481374535335) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-68381278553) (481374535335))
  have hInt18 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2449641633379214320598079009648151555325169650952190175787967041606693465832872711118872772997266980839734915166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1179195103005189719425278002562995936786311085557154686170484602137716678941079800083049069050542328126665742892616415867724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-68381278553 : Int) * (2466321488905496338514743518194493648285025885498786873915801328250153015708987878367045924110752971687381614082080108 : Int) * (1179195103005189719425278002562995936786311085557154686170484602137716678941079800083049069050542328126665742892616415867724609375 : Int) = (-168650216734096444216698258815008893794167565815108028568816500495281101432069284896317450112360697779527364587757467270808323724 : Int) * 481374535335 * 2449641633379214320598079009648151555325169650952190175787967041606693465832872711118872772997266980839734915166015625 := rfl
  have hBridge22 : (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogH0) = N3.frac (-168650216734096444216698258815008893794167565815108028568816500495281101432069284896317450112360697779527364587757467270808323724) (1179195103005189719425278002562995936786311085557154686170484602137716678941079800083049069050542328126665742892616415867724609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1179195103005189719425278002562995936786311085557154686170484602137716678941079800083049069050542328126665742892616415867724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1179195103005189719425278002562995936786311085557154686170484602137716678941079800083049069050542328126665742892616415867724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-168650216734096444216698258815008893794167565815108028568816500495281101432069284896317450112360697779527364587757467270808323724 : Int) * (1179195103005189719425278002562995936786311085557154686170484602137716678941079800083049069050542328126665742892616415867724609375 : Int) = (-337300433468192888433396517630017787588335131630216057137633000990562202864138569792634900224721395559054729175514934541616647448 : Int) * 1 * 1179195103005189719425278002562995936786311085557154686170484602137716678941079800083049069050542328126665742892616415867724609375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogH0)) = N3.frac (-337300433468192888433396517630017787588335131630216057137633000990562202864138569792634900224721395559054729175514934541616647448) (1179195103005189719425278002562995936786311085557154686170484602137716678941079800083049069050542328126665742892616415867724609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (154809407666844726349598787746443393128000963272409481810918575257949740182675000529490665461147948045015315365762492542923378544082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74521306681113966632133347215123480165872195872688515332579063494315783945219156397204448050580026985857969097152405415821143889165914130171614990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68381278553 : Int) * (10453135996095143985178386629321866672749542679832778904183794716643604229771265946042032421996031900184209255036843199614343828641 : Int) * (74521306681113966632133347215123480165872195872688515332579063494315783945219156397204448050580026985857969097152405415821143889165914130171614990234375 : Int) = (714798804301373161141125759494789322443213772393007349707054163627376006061877952131743286894767901627170305080714993110612227520616720436473 : Int) * 481374535335 * 154809407666844726349598787746443393128000963272409481810918575257949740182675000529490665461147948045015315365762492542923378544082275390625 := rfl
  have hBridge32 : ((-q11EdgeS001G013082F02LogY) * q11EdgeS001G013082F02LogP6) = N3.frac (714798804301373161141125759494789322443213772393007349707054163627376006061877952131743286894767901627170305080714993110612227520616720436473) (74521306681113966632133347215123480165872195872688515332579063494315783945219156397204448050580026985857969097152405415821143889165914130171614990234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (481374535335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-68381278553 : Int) * (-68381278553 : Int) * (231721443268987163562225 : Int) = (4675999256542977773809 : Int) * 481374535335 * 481374535335 := rfl
  have hBridge37 : (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) = N3.frac (4675999256542977773809) (231721443268987163562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G013082F02LogY ^ 2) = (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogY) := pow_two q11EdgeS001G013082F02LogY
  have hBridge39 : (q11EdgeS001G013082F02LogY ^ 2) = N3.frac (4675999256542977773809) (231721443268987163562225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 231721443268987163562225 - (4675999256542977773809 : Int) * 1) * (231721443268987163562225 : Int) = (227045444012444185788416 : Int) * 1 * 231721443268987163562225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G013082F02LogY ^ 2)) = N3.frac (227045444012444185788416) (231721443268987163562225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (74521306681113966632133347215123480165872195872688515332579063494315783945219156397204448050580026985857969097152405415821143889165914130171614990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (231721443268987163562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (73017511565212679207382161474976671293245902946210092239581446729038187317315866261443331008829242992345213565655068337929354009125473327513600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (227045444012444185788416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (714798804301373161141125759494789322443213772393007349707054163627376006061877952131743286894767901627170305080714993110612227520616720436473 : Int) * 231721443268987163562225 * (73017511565212679207382161474976671293245902946210092239581446729038187317315866261443331008829242992345213565655068337929354009125473327513600000000000 : Int) = (714798804301373161141125759494789322443213772393007349707054163627376006061877952131743286894767901627170305080714993110612227520616720436473 : Int) * 74521306681113966632133347215123480165872195872688515332579063494315783945219156397204448050580026985857969097152405415821143889165914130171614990234375 * (227045444012444185788416 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G013082F02LogY) * q11EdgeS001G013082F02LogP6) / ((1 : Rat) - (q11EdgeS001G013082F02LogY ^ 2))) = N3.frac (714798804301373161141125759494789322443213772393007349707054163627376006061877952131743286894767901627170305080714993110612227520616720436473) (73017511565212679207382161474976671293245902946210092239581446729038187317315866261443331008829242992345213565655068337929354009125473327513600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (73017511565212679207382161474976671293245902946210092239581446729038187317315866261443331008829242992345213565655068337929354009125473327513600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (36508755782606339603691080737488335646622951473105046119790723364519093658657933130721665504414621496172606782827534168964677004562736663756800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (714798804301373161141125759494789322443213772393007349707054163627376006061877952131743286894767901627170305080714993110612227520616720436473 : Int) * (36508755782606339603691080737488335646622951473105046119790723364519093658657933130721665504414621496172606782827534168964677004562736663756800000000000 : Int) = (714798804301373161141125759494789322443213772393007349707054163627376006061877952131743286894767901627170305080714993110612227520616720436473 : Int) * 1 * 73017511565212679207382161474976671293245902946210092239581446729038187317315866261443331008829242992345213565655068337929354009125473327513600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G013082F02LogY) * q11EdgeS001G013082F02LogP6) / ((1 : Rat) - (q11EdgeS001G013082F02LogY ^ 2)))) = N3.frac (714798804301373161141125759494789322443213772393007349707054163627376006061877952131743286894767901627170305080714993110612227520616720436473) (36508755782606339603691080737488335646622951473105046119790723364519093658657933130721665504414621496172606782827534168964677004562736663756800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G013082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G013082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G013082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G013082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((825986513565 : Int) * 274877906944 - (206496628391 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G013082F02LogUp - q11EdgeS001G013082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (825986513564 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (206496628391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (825986513564 : Int) = (1 : Int) * 1099511627776 * (206496628391 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G013082F02LogUp - q11EdgeS001G013082F02LogDown) / q11EdgeS001G013082F02LogDown) = N3.frac (1) (825986513564) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1179195103005189719425278002562995936786311085557154686170484602137716678941079800083049069050542328126665742892616415867724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (36508755782606339603691080737488335646622951473105046119790723364519093658657933130721665504414621496172606782827534168964677004562736663756800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (80319262721733947128120377622474338422570493240831101463539591401942006049047452887587664109712167291579734922220575171722289410038020660264960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-337300433468192888433396517630017787588335131630216057137633000990562202864138569792634900224721395559054729175514934541616647448 : Int) * 36508755782606339603691080737488335646622951473105046119790723364519093658657933130721665504414621496172606782827534168964677004562736663756800000000000 - (714798804301373161141125759494789322443213772393007349707054163627376006061877952131743286894767901627170305080714993110612227520616720436473 : Int) * 1179195103005189719425278002562995936786311085557154686170484602137716678941079800083049069050542328126665742892616415867724609375) * (80319262721733947128120377622474338422570493240831101463539591401942006049047452887587664109712167291579734922220575171722289410038020660264960000000000 : Int) = (-22974758006285280417241346728301334795410443787657739923662769718349819236848891014791453138555396433714955779976837126489069046132600091591132963268951 : Int) * 1179195103005189719425278002562995936786311085557154686170484602137716678941079800083049069050542328126665742892616415867724609375 * 36508755782606339603691080737488335646622951473105046119790723364519093658657933130721665504414621496172606782827534168964677004562736663756800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082F02LogY) * q11EdgeS001G013082F02LogP6) / ((1 : Rat) - (q11EdgeS001G013082F02LogY ^ 2))))) = N3.frac (-22974758006285280417241346728301334795410443787657739923662769718349819236848891014791453138555396433714955779976837126489069046132600091591132963268951) (80319262721733947128120377622474338422570493240831101463539591401942006049047452887587664109712167291579734922220575171722289410038020660264960000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G013082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (80319262721733947128120377622474338422570493240831101463539591401942006049047452887587664109712167291579734922220575171722289410038020660264960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (784367800016933077423050562719475961157914973054991225229878822284589902822729032105348282321407883706833348849810304411350482519902545510400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-22974758006285280417241346728301334795410443787657739923662769718349819236848891014791453138555396433714955779976837126489069046132600091591132963268951 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 80319262721733947128120377622474338422570493240831101463539591401942006049047452887587664109712167291579734922220575171722289410038020660264960000000000) * (784367800016933077423050562719475961157914973054991225229878822284589902822729032105348282321407883706833348849810304411350482519902545510400000000000000000000 : Int) = (2494048774363591235133989145473682066910526036363681512951428948348485459993192131058570187401324452232850839813604742319782579674753073614527849048110911347809 : Int) * 80319262721733947128120377622474338422570493240831101463539591401942006049047452887587664109712167291579734922220575171722289410038020660264960000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082F02LogY) * q11EdgeS001G013082F02LogP6) / ((1 : Rat) - (q11EdgeS001G013082F02LogY ^ 2))))) + ((q11EdgeS001G013082F02LogK : Rat) * L2.lo)) = N3.frac (2494048774363591235133989145473682066910526036363681512951428948348485459993192131058570187401324452232850839813604742319782579674753073614527849048110911347809) (784367800016933077423050562719475961157914973054991225229878822284589902822729032105348282321407883706833348849810304411350482519902545510400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1179195103005189719425278002562995936786311085557154686170484602137716678941079800083049069050542328126665742892616415867724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (36508755782606339603691080737488335646622951473105046119790723364519093658657933130721665504414621496172606782827534168964677004562736663756800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (401596313608669735640601888112371692112852466204155507317697957009710030245237264437938320548560836457898674611102875858611447050190103301324800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-337300433468192888433396517630017787588335131630216057137633000990562202864138569792634900224721395559054729175514934541616647448 : Int) * 36508755782606339603691080737488335646622951473105046119790723364519093658657933130721665504414621496172606782827534168964677004562736663756800000000000 + (714798804301373161141125759494789322443213772393007349707054163627376006061877952131743286894767901627170305080714993110612227520616720436473 : Int) * 1179195103005189719425278002562995936786311085557154686170484602137716678941079800083049069050542328126665742892616415867724609375) * (401596313608669735640601888112371692112852466204155507317697957009710030245237264437938320548560836457898674611102875858611447050190103301324800000000000 : Int) = (-114873790015700828391576524096401907268166853844537996625667686898193904584442182940595950745878629856889885064086438920669615382229531452502096966742349 : Int) * 1179195103005189719425278002562995936786311085557154686170484602137716678941079800083049069050542328126665742892616415867724609375 * 36508755782606339603691080737488335646622951473105046119790723364519093658657933130721665504414621496172606782827534168964677004562736663756800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082F02LogY) * q11EdgeS001G013082F02LogP6) / ((1 : Rat) - (q11EdgeS001G013082F02LogY ^ 2))))) = N3.frac (-114873790015700828391576524096401907268166853844537996625667686898193904584442182940595950745878629856889885064086438920669615382229531452502096966742349) (401596313608669735640601888112371692112852466204155507317697957009710030245237264437938320548560836457898674611102875858611447050190103301324800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (401596313608669735640601888112371692112852466204155507317697957009710030245237264437938320548560836457898674611102875858611447050190103301324800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (825986513564 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (401596313608669735640601888112371692112852466204155507317697957009710030245237264437938320548560836457898674611102875858611447050190103301324800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-114873790015700828391576524096401907268166853844537996625667686898193904584442182940595950745878629856889885064086438920669615382229531452502096966742349 : Int) * 825986513564 + (1 : Int) * 401596313608669735640601888112371692112852466204155507317697957009710030245237264437938320548560836457898674611102875858611447050190103301324800000000000) * (401596313608669735640601888112371692112852466204155507317697957009710030245237264437938320548560836457898674611102875858611447050190103301324800000000000 : Int) = (-114873790015214626368887502544734036714242091758623300038184464115866028599163488717476046459259470128678493857331136810789871515411168637218896966742349 : Int) * 401596313608669735640601888112371692112852466204155507317697957009710030245237264437938320548560836457898674611102875858611447050190103301324800000000000 * 825986513564 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082F02LogY) * q11EdgeS001G013082F02LogP6) / ((1 : Rat) - (q11EdgeS001G013082F02LogY ^ 2))))) + ((q11EdgeS001G013082F02LogUp - q11EdgeS001G013082F02LogDown) / q11EdgeS001G013082F02LogDown)) = N3.frac (-114873790015214626368887502544734036714242091758623300038184464115866028599163488717476046459259470128678493857331136810789871515411168637218896966742349) (401596313608669735640601888112371692112852466204155507317697957009710030245237264437938320548560836457898674611102875858611447050190103301324800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G013082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (401596313608669735640601888112371692112852466204155507317697957009710030245237264437938320548560836457898674611102875858611447050190103301324800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (784367800016933077423050562719475961157914973054991225229878822284589902822729032105348282321407883706833348849810304411350482519902545510400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-114873790015214626368887502544734036714242091758623300038184464115866028599163488717476046459259470128678493857331136810789871515411168637218896966742349 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 401596313608669735640601888112371692112852466204155507317697957009710030245237264437938320548560836457898674611102875858611447050190103301324800000000000) * (784367800016933077423050562719475961157914973054991225229878822284589902822729032105348282321407883706833348849810304411350482519902545510400000000000000000000 : Int) = (2494048774395254859585800107709650789451567318825062876312158727268219532496452787584995518230901988096300012948948205218112593519103359161461101166965123294111 : Int) * 401596313608669735640601888112371692112852466204155507317697957009710030245237264437938320548560836457898674611102875858611447050190103301324800000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082F02LogY) * q11EdgeS001G013082F02LogP6) / ((1 : Rat) - (q11EdgeS001G013082F02LogY ^ 2))))) + ((q11EdgeS001G013082F02LogUp - q11EdgeS001G013082F02LogDown) / q11EdgeS001G013082F02LogDown)) + ((q11EdgeS001G013082F02LogK : Rat) * L2.hi)) = N3.frac (2494048774395254859585800107709650789451567318825062876312158727268219532496452787584995518230901988096300012948948205218112593519103359161461101166965123294111) (784367800016933077423050562719475961157914973054991225229878822284589902822729032105348282321407883706833348849810304411350482519902545510400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (784367800016933077423050562719475961157914973054991225229878822284589902822729032105348282321407883706833348849810304411350482519902545510400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3496109385920 : Int) * 784367800016933077423050562719475961157914973054991225229878822284589902822729032105348282321407883706833348849810304411350482519902545510400000000000000000000 ≤ (2494048774363591235133989145473682066910526036363681512951428948348485459993192131058570187401324452232850839813604742319782579674753073614527849048110911347809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 628670500021647921785884169092740995802109403844008810460658384779134846137684690351507476709472109377736994242375984043982058159274295004440273816303681142784 rfl
  have hInt115 : (2494048774363591235133989145473682066910526036363681512951428948348485459993192131058570187401324452232850839813604742319782579674753073614527849048110911347809 : Int) * 1099511627776 < ((3496109385920 : Int)+1) * 784367800016933077423050562719475961157914973054991225229878822284589902822729032105348282321407883706833348849810304411350482519902545510400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155697299995285155637166393626734965355805569210982414769220437505455056685044341753840805611935774329096354607434320367368424360628250505959726183696318857215 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082F02LogY) * q11EdgeS001G013082F02LogP6) / ((1 : Rat) - (q11EdgeS001G013082F02LogY ^ 2))))) + ((q11EdgeS001G013082F02LogK : Rat) * L2.lo))) = N3.frac (3496109385920) 1099511627776 := root129_rdn_cert (3496109385920 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (784367800016933077423050562719475961157914973054991225229878822284589902822729032105348282321407883706833348849810304411350482519902545510400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3496109385966 : Int)-1) * 784367800016933077423050562719475961157914973054991225229878822284589902822729032105348282321407883706833348849810304411350482519902545510400000000000000000000 < (2494048774395254859585800107709650789451567318825062876312158727268219532496452787584995518230901988096300012948948205218112593519103359161461101166965123294111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146642761558286196859443584039926188823958302635528770429532289082316744103231704558947675870135358452976744184408599571408307602646229059235870928520804827135 rfl
  have hInt119 : (2494048774395254859585800107709650789451567318825062876312158727268219532496452787584995518230901988096300012948948205218112593519103359161461101166965123294111 : Int) * 1099511627776 ≤ (3496109385966 : Int) * 784367800016933077423050562719475961157914973054991225229878822284589902822729032105348282321407883706833348849810304411350482519902545510400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 637725038458646880563606978679549772333956670419462454800346533202273158719497327546400606451272525253856604665401704839942174917256316451164129071479195172864 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082F02LogY) * q11EdgeS001G013082F02LogP6) / ((1 : Rat) - (q11EdgeS001G013082F02LogY ^ 2))))) + ((q11EdgeS001G013082F02LogUp - q11EdgeS001G013082F02LogDown) / q11EdgeS001G013082F02LogDown)) + ((q11EdgeS001G013082F02LogK : Rat) * L2.hi))) = N3.frac (3496109385966) 1099511627776 := root129_rup_cert (3496109385966 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G013082F02LogPositive.lo = N3.frac (54626709155) (17179869184) := rfl
  have hBridge122 : q11EdgeS001G013082F02LogPositive.hi = N3.frac (1748054692983) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3496109385920 : Int) * 17179869184 = (54626709155 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082F02LogY) * q11EdgeS001G013082F02LogP6) / ((1 : Rat) - (q11EdgeS001G013082F02LogY ^ 2))))) + ((q11EdgeS001G013082F02LogK : Rat) * L2.lo))) = q11EdgeS001G013082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3496109385966 : Int) * 549755813888 = (1748054692983 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G013082F02LogY * q11EdgeS001G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082F02LogY) * q11EdgeS001G013082F02LogP6) / ((1 : Rat) - (q11EdgeS001G013082F02LogY ^ 2))))) + ((q11EdgeS001G013082F02LogUp - q11EdgeS001G013082F02LogDown) / q11EdgeS001G013082F02LogDown)) + ((q11EdgeS001G013082F02LogK : Rat) * L2.hi))) = q11EdgeS001G013082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G013082F02LogValue : QI := ⟨((54626709155 : Rat) / 17179869184), ((1748054692983 : Rat) / 549755813888)⟩
theorem q11EdgeS001G013082F02LogValue_exact : logI q11EdgeS001G013082F02LogArgument = q11EdgeS001G013082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G013082F02LogArgument q11EdgeS001G013082F02LogK q11EdgeS001G013082F02LogPositive q11EdgeS001G013082F02LogValue q11EdgeS001G013082F02LogK_exact q11EdgeS001G013082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F02LogArgument = N3.frac (147219757861376474505290596600941671073881) (6124110115173001632499805317872025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6124110115173001632499805317872025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6124110115173001632499805317872024999999 rfl
  have hInt7 : (0 : Int) * 6124110115173001632499805317872025000000 < (147219757861376474505290596600941671073881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147219757861376474505290596600941671073880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G013082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082F02LogPositive.lo = N3.frac (54626709155) (17179869184) := rfl
  have hBridge10 : q11EdgeS001G013082F02LogPositive.hi = N3.frac (1748054692983) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G013082F02LogValue.lo = N3.frac (54626709155) (17179869184) := rfl
  have hBridge12 : q11EdgeS001G013082F02LogValue.hi = N3.frac (1748054692983) (549755813888) := rfl
  have hInt13 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (54626709155 : Int) * 17179869184 = (54626709155 : Int) * 17179869184 := rfl
  have hBridge16 : q11EdgeS001G013082F02LogPositive.lo = q11EdgeS001G013082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1748054692983 : Int) * 549755813888 = (1748054692983 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G013082F02LogPositive.hi = q11EdgeS001G013082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G013082F02AtanMagnitude : Rat := ((383621953951105459109 : Rat) / 7345359631250000000)
def q11EdgeS001G013082F02AtanReduced : Rat := ((7345359631250000000 : Rat) / 383621953951105459109)
def q11EdgeS001G013082F02AtanRatio : Rat := ((7345359631250000000 : Rat) / 383621953951105459109)
def q11EdgeS001G013082F02AtanDown : Rat := ((21052779283 : Rat) / 1099511627776)
def q11EdgeS001G013082F02AtanUp : Rat := ((5263194821 : Rat) / 274877906944)
def q11EdgeS001G013082F02AtanIndex : Nat := 0
theorem q11EdgeS001G013082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G013082F02AtanArgument = q11EdgeS001G013082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G013082F02AtanArgument = N3.frac (383621953951105459109) (7345359631250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt5 : (0 : Int) * 7345359631250000000 ≤ (383621953951105459109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383621953951105459109 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G013082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G013082F02AtanMagnitude = N3.frac (383621953951105459109) (7345359631250000000) := rfl
  have hInt8 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (383621953951105459109 : Int) * 7345359631250000000 = (383621953951105459109 : Int) * 7345359631250000000 := rfl
  have hBridge11 : q11EdgeS001G013082F02AtanArgument = q11EdgeS001G013082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G013082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G013082F02AtanMagnitude = q11EdgeS001G013082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G013082F02AtanMagnitude = N3.frac (383621953951105459109) (7345359631250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt5 : (1 : Int) * 7345359631250000000 < (383621953951105459109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376276594319855459108 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G013082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (383621953951105459109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (383621953951105459109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7345359631250000000 * (383621953951105459109 : Int) = (7345359631250000000 : Int) * 1 * (383621953951105459109 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G013082F02AtanMagnitude) = N3.frac (7345359631250000000) (383621953951105459109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G013082F02AtanReduced = N3.frac (7345359631250000000) (383621953951105459109) := rfl
  have hInt14 : (383621953951105459109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (383621953951105459109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7345359631250000000 : Int) * 383621953951105459109 = (7345359631250000000 : Int) * 383621953951105459109 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G013082F02AtanMagnitude) = q11EdgeS001G013082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G013082F02AtanIndex_exact : atIdx q11EdgeS001G013082F02AtanReduced = q11EdgeS001G013082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G013082F02AtanReduced = N3.frac (7345359631250000000) (383621953951105459109) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (383621953951105459109 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383621953951105459108 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7345359631250000000 : Int) * 8 < (1 : Int) * 383621953951105459109 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 324859076901105459108 rfl
  have hBridge13 : q11EdgeS001G013082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G013082F02AtanIndex]
theorem q11EdgeS001G013082F02AtanRatio_exact : (q11EdgeS001G013082F02AtanReduced - (q11EdgeS001G013082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G013082F02AtanReduced * ((q11EdgeS001G013082F02AtanIndex : Rat) / 4)) = q11EdgeS001G013082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G013082F02AtanReduced = N3.frac (7345359631250000000) (383621953951105459109) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G013082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G013082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G013082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G013082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (383621953951105459109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (383621953951105459109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7345359631250000000 : Int) * 1 - (0 : Int) * 383621953951105459109) * (383621953951105459109 : Int) = (7345359631250000000 : Int) * 383621953951105459109 * 1 := rfl
  have hBridge16 : (q11EdgeS001G013082F02AtanReduced - ((q11EdgeS001G013082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (7345359631250000000) (383621953951105459109) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (383621953951105459109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7345359631250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 383621953951105459109 * 1 := rfl
  have hBridge22 : (q11EdgeS001G013082F02AtanReduced * ((q11EdgeS001G013082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G013082F02AtanReduced * ((q11EdgeS001G013082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (383621953951105459109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (383621953951105459109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7345359631250000000 : Int) * 1 * (383621953951105459109 : Int) = (7345359631250000000 : Int) * 383621953951105459109 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082F02AtanReduced - ((q11EdgeS001G013082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082F02AtanReduced * ((q11EdgeS001G013082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7345359631250000000) (383621953951105459109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G013082F02AtanRatio = N3.frac (7345359631250000000) (383621953951105459109) := rfl
  have hInt35 : (383621953951105459109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (383621953951105459109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7345359631250000000 : Int) * 383621953951105459109 = (7345359631250000000 : Int) * 383621953951105459109 := rfl
  have hBridge38 : ((q11EdgeS001G013082F02AtanReduced - ((q11EdgeS001G013082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082F02AtanReduced * ((q11EdgeS001G013082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G013082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G013082F02AtanDown_exact : rdn q11EdgeS001G013082F02AtanRatio = q11EdgeS001G013082F02AtanDown := by
  have hBridge1 : q11EdgeS001G013082F02AtanRatio = N3.frac (7345359631250000000) (383621953951105459109) := rfl
  have hInt2 : 0 < (383621953951105459109 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (21052779283 : Int) * 383621953951105459109 ≤ (7345359631250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109993613121841161153 rfl
  have hInt4 : (7345359631250000000 : Int) * 1099511627776 < ((21052779283 : Int)+1) * 383621953951105459109 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273628340829264297955 rfl
  have hBridge5 : (rdn q11EdgeS001G013082F02AtanRatio) = N3.frac (21052779283) 1099511627776 := root129_rdn_cert (21052779283 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082F02AtanDown = N3.frac (21052779283) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21052779283 : Int) * 1099511627776 = (21052779283 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G013082F02AtanRatio) = q11EdgeS001G013082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G013082F02AtanUp_exact : rup q11EdgeS001G013082F02AtanRatio = q11EdgeS001G013082F02AtanUp := by
  have hBridge1 : q11EdgeS001G013082F02AtanRatio = N3.frac (7345359631250000000) (383621953951105459109) := rfl
  have hInt2 : 0 < (383621953951105459109 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((21052779284 : Int)-1) * 383621953951105459109 < (7345359631250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109993613121841161152 rfl
  have hInt4 : (7345359631250000000 : Int) * 1099511627776 ≤ (21052779284 : Int) * 383621953951105459109 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 273628340829264297956 rfl
  have hBridge5 : (rup q11EdgeS001G013082F02AtanRatio) = N3.frac (21052779284) 1099511627776 := root129_rup_cert (21052779284 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082F02AtanUp = N3.frac (5263194821) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21052779284 : Int) * 274877906944 = (5263194821 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G013082F02AtanRatio) = q11EdgeS001G013082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G013082F02AtanH0 : Rat := ((8946402616672708240264587282154176484750238141599376291091167096026285200407564890667742957443526303717625472689916044291693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G013082F02AtanH1 : Rat := ((2466522479501546128288298162229153448573772343766803019012267971730007416412622286157585160259008923 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G013082F02AtanH2 : Rat := ((1224104463102385447653069617276370214942479594742193751753318046917309478813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G013082F02AtanH3 : Rat := ((144647416368963271448756822082077365379154182857519 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G013082F02AtanH4 : Rat := ((13294195040121072495821135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G013082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082F02AtanP1 : Rat := ((443219515538713994089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G013082F02AtanP2 : Rat := ((196443538954372335657891661097323126939921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G013082F02AtanP3 : Rat := ((87067610166067397222795927626410496363180942018350598252126969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G013082F02AtanP4 : Rat := ((38590063996918001282746146122409661760385696916698687252978738834925976709543486241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G013082F02AtanP5 : Rat := ((17103869469321965531237940609744542696627523596377097228544481061922804418466147207002754431722526829449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G013082F02AtanP6 : Rat := ((7580768740030282777797338292682958170386497774108320657676728630385200194658676911470240531812044666260561369722932497126961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G013082F02AtanH6_exact : hsum (-q11EdgeS001G013082F02AtanDown ^ 2) 6 0 = q11EdgeS001G013082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G013082F02AtanDown = N3.frac (21052779283) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21052779283 : Int) * (21052779283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443219515538713994089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanDown) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F02AtanDown ^ 2) = (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanDown) := pow_two q11EdgeS001G013082F02AtanDown
  have hBridge8 : (q11EdgeS001G013082F02AtanDown ^ 2) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F02AtanDown ^ 2)) = N3.frac (-443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G013082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G013082F02AtanH5_exact : hsum (-q11EdgeS001G013082F02AtanDown ^ 2) 5 1 = q11EdgeS001G013082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G013082F02AtanDown = N3.frac (21052779283) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21052779283 : Int) * (21052779283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443219515538713994089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanDown) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F02AtanDown ^ 2) = (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanDown) := pow_two q11EdgeS001G013082F02AtanDown
  have hBridge8 : (q11EdgeS001G013082F02AtanDown ^ 2) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F02AtanDown ^ 2)) = N3.frac (-443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-443219515538713994089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F02AtanDown ^ 2)) * q11EdgeS001G013082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082F02AtanDown ^ 2)) * q11EdgeS001G013082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082F02AtanDown ^ 2)) * q11EdgeS001G013082F02AtanH6)) = q11EdgeS001G013082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F02AtanDown ^ 2) 5 0 q11EdgeS001G013082F02AtanH6 q11EdgeS001G013082F02AtanH5 q11EdgeS001G013082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f07b7c19d912702a : q11EdgeS001G013082F02AtanH4 = N3.frac (13294195040121072495821135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G013082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F02AtanH4_exact : hsum (-q11EdgeS001G013082F02AtanDown ^ 2) 4 2 = q11EdgeS001G013082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G013082F02AtanDown = N3.frac (21052779283) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21052779283 : Int) * (21052779283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443219515538713994089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanDown) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F02AtanDown ^ 2) = (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanDown) := pow_two q11EdgeS001G013082F02AtanDown
  have hBridge8 : (q11EdgeS001G013082F02AtanDown ^ 2) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F02AtanDown ^ 2)) = N3.frac (-443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F02AtanH4 = N3.frac (13294195040121072495821135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f07b7c19d912702a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-443219515538713994089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-443219515538713994089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F02AtanDown ^ 2)) * q11EdgeS001G013082F02AtanH5) = N3.frac (-443219515538713994089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-443219515538713994089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294195040121072495821135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082F02AtanDown ^ 2)) * q11EdgeS001G013082F02AtanH5)) = N3.frac (13294195040121072495821135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294195040121072495821135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294195040121072495821135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082F02AtanDown ^ 2)) * q11EdgeS001G013082F02AtanH5)) = q11EdgeS001G013082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F02AtanDown ^ 2) 4 1 q11EdgeS001G013082F02AtanH5 q11EdgeS001G013082F02AtanH4 q11EdgeS001G013082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_56baf2886ec6f24f : q11EdgeS001G013082F02AtanH3 = N3.frac (144647416368963271448756822082077365379154182857519) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G013082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F02AtanH3_exact : hsum (-q11EdgeS001G013082F02AtanDown ^ 2) 3 3 = q11EdgeS001G013082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G013082F02AtanDown = N3.frac (21052779283) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21052779283 : Int) * (21052779283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443219515538713994089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanDown) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F02AtanDown ^ 2) = (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanDown) := pow_two q11EdgeS001G013082F02AtanDown
  have hBridge8 : (q11EdgeS001G013082F02AtanDown ^ 2) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F02AtanDown ^ 2)) = N3.frac (-443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F02AtanH3 = N3.frac (144647416368963271448756822082077365379154182857519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_56baf2886ec6f24f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F02AtanH4 = N3.frac (13294195040121072495821135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f07b7c19d912702a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-443219515538713994089 : Int) * (13294195040121072495821135 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-5892246685159636201139479547807652397591271015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F02AtanDown ^ 2)) * q11EdgeS001G013082F02AtanH4) = N3.frac (-5892246685159636201139479547807652397591271015) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-5892246685159636201139479547807652397591271015 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144647416368963271448756822082077365379154182857519 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082F02AtanDown ^ 2)) * q11EdgeS001G013082F02AtanH4)) = N3.frac (144647416368963271448756822082077365379154182857519) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144647416368963271448756822082077365379154182857519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144647416368963271448756822082077365379154182857519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082F02AtanDown ^ 2)) * q11EdgeS001G013082F02AtanH4)) = q11EdgeS001G013082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F02AtanDown ^ 2) 3 2 q11EdgeS001G013082F02AtanH4 q11EdgeS001G013082F02AtanH3 q11EdgeS001G013082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_648c1cf671861a80 : q11EdgeS001G013082F02AtanH2 = N3.frac (1224104463102385447653069617276370214942479594742193751753318046917309478813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G013082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F02AtanH2_exact : hsum (-q11EdgeS001G013082F02AtanDown ^ 2) 2 4 = q11EdgeS001G013082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G013082F02AtanDown = N3.frac (21052779283) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21052779283 : Int) * (21052779283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443219515538713994089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanDown) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F02AtanDown ^ 2) = (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanDown) := pow_two q11EdgeS001G013082F02AtanDown
  have hBridge8 : (q11EdgeS001G013082F02AtanDown ^ 2) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F02AtanDown ^ 2)) = N3.frac (-443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F02AtanH2 = N3.frac (1224104463102385447653069617276370214942479594742193751753318046917309478813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_648c1cf671861a80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F02AtanH3 = N3.frac (144647416368963271448756822082077365379154182857519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_56baf2886ec6f24f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-443219515538713994089 : Int) * (144647416368963271448756822082077365379154182857519 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-64110557806978549631110147694463305193349158522037244991010115695205191 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F02AtanDown ^ 2)) * q11EdgeS001G013082F02AtanH3) = N3.frac (-64110557806978549631110147694463305193349158522037244991010115695205191) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-64110557806978549631110147694463305193349158522037244991010115695205191 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224104463102385447653069617276370214942479594742193751753318046917309478813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082F02AtanDown ^ 2)) * q11EdgeS001G013082F02AtanH3)) = N3.frac (1224104463102385447653069617276370214942479594742193751753318046917309478813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224104463102385447653069617276370214942479594742193751753318046917309478813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224104463102385447653069617276370214942479594742193751753318046917309478813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082F02AtanDown ^ 2)) * q11EdgeS001G013082F02AtanH3)) = q11EdgeS001G013082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F02AtanDown ^ 2) 2 3 q11EdgeS001G013082F02AtanH3 q11EdgeS001G013082F02AtanH2 q11EdgeS001G013082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7f593e47c9352818 : q11EdgeS001G013082F02AtanH1 = N3.frac (2466522479501546128288298162229153448573772343766803019012267971730007416412622286157585160259008923) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G013082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F02AtanH1_exact : hsum (-q11EdgeS001G013082F02AtanDown ^ 2) 1 5 = q11EdgeS001G013082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G013082F02AtanDown = N3.frac (21052779283) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21052779283 : Int) * (21052779283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443219515538713994089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanDown) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F02AtanDown ^ 2) = (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanDown) := pow_two q11EdgeS001G013082F02AtanDown
  have hBridge8 : (q11EdgeS001G013082F02AtanDown ^ 2) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F02AtanDown ^ 2)) = N3.frac (-443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F02AtanH1 = N3.frac (2466522479501546128288298162229153448573772343766803019012267971730007416412622286157585160259008923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f593e47c9352818
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F02AtanH2 = N3.frac (1224104463102385447653069617276370214942479594742193751753318046917309478813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_648c1cf671861a80
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-443219515538713994089 : Int) * (1224104463102385447653069617276370214942479594742193751753318046917309478813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-542546987105016877951908396679243792351379555130930276565085304656366864017549118936050152736357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F02AtanDown ^ 2)) * q11EdgeS001G013082F02AtanH2) = N3.frac (-542546987105016877951908396679243792351379555130930276565085304656366864017549118936050152736357) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-542546987105016877951908396679243792351379555130930276565085304656366864017549118936050152736357 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466522479501546128288298162229153448573772343766803019012267971730007416412622286157585160259008923 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082F02AtanDown ^ 2)) * q11EdgeS001G013082F02AtanH2)) = N3.frac (2466522479501546128288298162229153448573772343766803019012267971730007416412622286157585160259008923) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466522479501546128288298162229153448573772343766803019012267971730007416412622286157585160259008923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466522479501546128288298162229153448573772343766803019012267971730007416412622286157585160259008923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082F02AtanDown ^ 2)) * q11EdgeS001G013082F02AtanH2)) = q11EdgeS001G013082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F02AtanDown ^ 2) 1 4 q11EdgeS001G013082F02AtanH2 q11EdgeS001G013082F02AtanH1 q11EdgeS001G013082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cd2872d6183d9bb4 : q11EdgeS001G013082F02AtanH0 = N3.frac (8946402616672708240264587282154176484750238141599376291091167096026285200407564890667742957443526303717625472689916044291693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G013082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F02AtanH0_exact : hsum (-q11EdgeS001G013082F02AtanDown ^ 2) 0 6 = q11EdgeS001G013082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G013082F02AtanDown = N3.frac (21052779283) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21052779283 : Int) * (21052779283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443219515538713994089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanDown) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F02AtanDown ^ 2) = (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanDown) := pow_two q11EdgeS001G013082F02AtanDown
  have hBridge8 : (q11EdgeS001G013082F02AtanDown ^ 2) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F02AtanDown ^ 2)) = N3.frac (-443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F02AtanH0 = N3.frac (8946402616672708240264587282154176484750238141599376291091167096026285200407564890667742957443526303717625472689916044291693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cd2872d6183d9bb4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F02AtanH1 = N3.frac (2466522479501546128288298162229153448573772343766803019012267971730007416412622286157585160259008923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f593e47c9352818
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-443219515538713994089 : Int) * (2466522479501546128288298162229153448573772343766803019012267971730007416412622286157585160259008923 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1093210898430022893172648836259659802192430553883180867067574387058809880789848723978191672151282207779018195654020256147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F02AtanDown ^ 2)) * q11EdgeS001G013082F02AtanH1) = N3.frac (-1093210898430022893172648836259659802192430553883180867067574387058809880789848723978191672151282207779018195654020256147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1093210898430022893172648836259659802192430553883180867067574387058809880789848723978191672151282207779018195654020256147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946402616672708240264587282154176484750238141599376291091167096026285200407564890667742957443526303717625472689916044291693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082F02AtanDown ^ 2)) * q11EdgeS001G013082F02AtanH1)) = N3.frac (8946402616672708240264587282154176484750238141599376291091167096026285200407564890667742957443526303717625472689916044291693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946402616672708240264587282154176484750238141599376291091167096026285200407564890667742957443526303717625472689916044291693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946402616672708240264587282154176484750238141599376291091167096026285200407564890667742957443526303717625472689916044291693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082F02AtanDown ^ 2)) * q11EdgeS001G013082F02AtanH1)) = q11EdgeS001G013082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F02AtanDown ^ 2) 0 5 q11EdgeS001G013082F02AtanH1 q11EdgeS001G013082F02AtanH0 q11EdgeS001G013082F02AtanH1_exact hBridge33
theorem q11EdgeS001G013082F02AtanP0_exact : (q11EdgeS001G013082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G013082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G013082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_da9d00017cde6aa2 : q11EdgeS001G013082F02AtanP1 = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G013082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F02AtanP1_exact : (q11EdgeS001G013082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G013082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G013082F02AtanP1 = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_da9d00017cde6aa2
  have hBridge2 : q11EdgeS001G013082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082F02AtanDown = N3.frac (21052779283) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21052779283 : Int) * (21052779283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443219515538713994089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanDown) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F02AtanDown ^ 2) = (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanDown) := pow_two q11EdgeS001G013082F02AtanDown
  have hBridge10 : (q11EdgeS001G013082F02AtanDown ^ 2) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (443219515538713994089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443219515538713994089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F02AtanP0 * (q11EdgeS001G013082F02AtanDown ^ 2)) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (443219515538713994089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (443219515538713994089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F02AtanP0 * (q11EdgeS001G013082F02AtanDown ^ 2)) = q11EdgeS001G013082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F02AtanDown ^ 2) 0 q11EdgeS001G013082F02AtanP0 q11EdgeS001G013082F02AtanP1 q11EdgeS001G013082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ae43ee3004994b0f : q11EdgeS001G013082F02AtanP2 = N3.frac (196443538954372335657891661097323126939921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G013082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F02AtanP2_exact : (q11EdgeS001G013082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G013082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G013082F02AtanP2 = N3.frac (196443538954372335657891661097323126939921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ae43ee3004994b0f
  have hBridge2 : q11EdgeS001G013082F02AtanP1 = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_da9d00017cde6aa2
  have hBridge3 : q11EdgeS001G013082F02AtanDown = N3.frac (21052779283) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21052779283 : Int) * (21052779283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443219515538713994089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanDown) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F02AtanDown ^ 2) = (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanDown) := pow_two q11EdgeS001G013082F02AtanDown
  have hBridge10 : (q11EdgeS001G013082F02AtanDown ^ 2) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (443219515538713994089 : Int) * (443219515538713994089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (196443538954372335657891661097323126939921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F02AtanP1 * (q11EdgeS001G013082F02AtanDown ^ 2)) = N3.frac (196443538954372335657891661097323126939921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (196443538954372335657891661097323126939921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (196443538954372335657891661097323126939921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F02AtanP1 * (q11EdgeS001G013082F02AtanDown ^ 2)) = q11EdgeS001G013082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F02AtanDown ^ 2) 1 q11EdgeS001G013082F02AtanP1 q11EdgeS001G013082F02AtanP2 q11EdgeS001G013082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e4335207f96e0d14 : q11EdgeS001G013082F02AtanP3 = N3.frac (87067610166067397222795927626410496363180942018350598252126969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G013082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F02AtanP3_exact : (q11EdgeS001G013082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G013082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G013082F02AtanP3 = N3.frac (87067610166067397222795927626410496363180942018350598252126969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e4335207f96e0d14
  have hBridge2 : q11EdgeS001G013082F02AtanP2 = N3.frac (196443538954372335657891661097323126939921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ae43ee3004994b0f
  have hBridge3 : q11EdgeS001G013082F02AtanDown = N3.frac (21052779283) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21052779283 : Int) * (21052779283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443219515538713994089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanDown) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F02AtanDown ^ 2) = (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanDown) := pow_two q11EdgeS001G013082F02AtanDown
  have hBridge10 : (q11EdgeS001G013082F02AtanDown ^ 2) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (196443538954372335657891661097323126939921 : Int) * (443219515538713994089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (87067610166067397222795927626410496363180942018350598252126969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F02AtanP2 * (q11EdgeS001G013082F02AtanDown ^ 2)) = N3.frac (87067610166067397222795927626410496363180942018350598252126969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87067610166067397222795927626410496363180942018350598252126969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (87067610166067397222795927626410496363180942018350598252126969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F02AtanP2 * (q11EdgeS001G013082F02AtanDown ^ 2)) = q11EdgeS001G013082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F02AtanDown ^ 2) 2 q11EdgeS001G013082F02AtanP2 q11EdgeS001G013082F02AtanP3 q11EdgeS001G013082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9d8843229a60e563 : q11EdgeS001G013082F02AtanP4 = N3.frac (38590063996918001282746146122409661760385696916698687252978738834925976709543486241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G013082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F02AtanP4_exact : (q11EdgeS001G013082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G013082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G013082F02AtanP4 = N3.frac (38590063996918001282746146122409661760385696916698687252978738834925976709543486241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9d8843229a60e563
  have hBridge2 : q11EdgeS001G013082F02AtanP3 = N3.frac (87067610166067397222795927626410496363180942018350598252126969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e4335207f96e0d14
  have hBridge3 : q11EdgeS001G013082F02AtanDown = N3.frac (21052779283) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21052779283 : Int) * (21052779283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443219515538713994089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanDown) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F02AtanDown ^ 2) = (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanDown) := pow_two q11EdgeS001G013082F02AtanDown
  have hBridge10 : (q11EdgeS001G013082F02AtanDown ^ 2) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (87067610166067397222795927626410496363180942018350598252126969 : Int) * (443219515538713994089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (38590063996918001282746146122409661760385696916698687252978738834925976709543486241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F02AtanP3 * (q11EdgeS001G013082F02AtanDown ^ 2)) = N3.frac (38590063996918001282746146122409661760385696916698687252978738834925976709543486241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38590063996918001282746146122409661760385696916698687252978738834925976709543486241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (38590063996918001282746146122409661760385696916698687252978738834925976709543486241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F02AtanP3 * (q11EdgeS001G013082F02AtanDown ^ 2)) = q11EdgeS001G013082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F02AtanDown ^ 2) 3 q11EdgeS001G013082F02AtanP3 q11EdgeS001G013082F02AtanP4 q11EdgeS001G013082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7340375c8a1cc33b : q11EdgeS001G013082F02AtanP5 = N3.frac (17103869469321965531237940609744542696627523596377097228544481061922804418466147207002754431722526829449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G013082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F02AtanP5_exact : (q11EdgeS001G013082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G013082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G013082F02AtanP5 = N3.frac (17103869469321965531237940609744542696627523596377097228544481061922804418466147207002754431722526829449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7340375c8a1cc33b
  have hBridge2 : q11EdgeS001G013082F02AtanP4 = N3.frac (38590063996918001282746146122409661760385696916698687252978738834925976709543486241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9d8843229a60e563
  have hBridge3 : q11EdgeS001G013082F02AtanDown = N3.frac (21052779283) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21052779283 : Int) * (21052779283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443219515538713994089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanDown) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F02AtanDown ^ 2) = (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanDown) := pow_two q11EdgeS001G013082F02AtanDown
  have hBridge10 : (q11EdgeS001G013082F02AtanDown ^ 2) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38590063996918001282746146122409661760385696916698687252978738834925976709543486241 : Int) * (443219515538713994089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (17103869469321965531237940609744542696627523596377097228544481061922804418466147207002754431722526829449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F02AtanP4 * (q11EdgeS001G013082F02AtanDown ^ 2)) = N3.frac (17103869469321965531237940609744542696627523596377097228544481061922804418466147207002754431722526829449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17103869469321965531237940609744542696627523596377097228544481061922804418466147207002754431722526829449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (17103869469321965531237940609744542696627523596377097228544481061922804418466147207002754431722526829449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F02AtanP4 * (q11EdgeS001G013082F02AtanDown ^ 2)) = q11EdgeS001G013082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F02AtanDown ^ 2) 4 q11EdgeS001G013082F02AtanP4 q11EdgeS001G013082F02AtanP5 q11EdgeS001G013082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_acafa64f43963636 : q11EdgeS001G013082F02AtanP6 = N3.frac (7580768740030282777797338292682958170386497774108320657676728630385200194658676911470240531812044666260561369722932497126961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G013082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F02AtanP6_exact : (q11EdgeS001G013082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G013082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G013082F02AtanP6 = N3.frac (7580768740030282777797338292682958170386497774108320657676728630385200194658676911470240531812044666260561369722932497126961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_acafa64f43963636
  have hBridge2 : q11EdgeS001G013082F02AtanP5 = N3.frac (17103869469321965531237940609744542696627523596377097228544481061922804418466147207002754431722526829449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7340375c8a1cc33b
  have hBridge3 : q11EdgeS001G013082F02AtanDown = N3.frac (21052779283) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21052779283 : Int) * (21052779283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (443219515538713994089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanDown) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F02AtanDown ^ 2) = (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanDown) := pow_two q11EdgeS001G013082F02AtanDown
  have hBridge10 : (q11EdgeS001G013082F02AtanDown ^ 2) = N3.frac (443219515538713994089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17103869469321965531237940609744542696627523596377097228544481061922804418466147207002754431722526829449 : Int) * (443219515538713994089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7580768740030282777797338292682958170386497774108320657676728630385200194658676911470240531812044666260561369722932497126961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F02AtanP5 * (q11EdgeS001G013082F02AtanDown ^ 2)) = N3.frac (7580768740030282777797338292682958170386497774108320657676728630385200194658676911470240531812044666260561369722932497126961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7580768740030282777797338292682958170386497774108320657676728630385200194658676911470240531812044666260561369722932497126961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7580768740030282777797338292682958170386497774108320657676728630385200194658676911470240531812044666260561369722932497126961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F02AtanP5 * (q11EdgeS001G013082F02AtanDown ^ 2)) = q11EdgeS001G013082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F02AtanDown ^ 2) 5 q11EdgeS001G013082F02AtanP5 q11EdgeS001G013082F02AtanP6 q11EdgeS001G013082F02AtanP5_exact hBridge19
def q11EdgeS001G013082F02AtanSeries : QI := ⟨((2960062504483165869087212774893906275809873296426141859339523207988918706524840046152680270710521648719247477999377330189499711246381812019705045245892009345477 : Rat) / (45045 * 2 ^ 520)), ((2960062504623785032537302646976470035227801784095733979595605545799350227511058129070044049562128507212270752197500109750513539073414525767286453112535384636987 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G013082F02AtanShifted : QI := ⟨((2960062504483165869087212774893906275809873296426141859339523207988918706524840046152680270710521648719247477999377330189499711246381812019705045245892009345477 : Rat) / (45045 * 2 ^ 520)), ((2960062504623785032537302646976470035227801784095733979595605545799350227511058129070044049562128507212270752197500109750513539073414525767286453112535384636987 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G013082F02AtanPositive : QI := ⟨((4575815883979762177579804475256908616800395348337537846451602685240389095747999555049651562740162702322247803550295790738916236099731939143537635706900521317768124235735843057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4575815883982444275286087127131146097840326222044472689780762166680891634455764220638314583076160768283373654642293143923299525602707514626350265554241323812634562009648905999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G013082F02AtanValue : QI := ⟨((1706058619137 : Rat) / 1099511627776), ((1706058619139 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_be4dd946297bd12a : q11EdgeS001G013082F02AtanSeries.lo = N3.frac (2960062504483165869087212774893906275809873296426141859339523207988918706524840046152680270710521648719247477999377330189499711246381812019705045245892009345477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_52a2341054e46239 : q11EdgeS001G013082F02AtanSeries.hi = N3.frac (2960062504623785032537302646976470035227801784095733979595605545799350227511058129070044049562128507212270752197500109750513539073414525767286453112535384636987) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F02AtanSeries_exact : atser q11EdgeS001G013082F02AtanRatio = q11EdgeS001G013082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G013082F02AtanRatio q11EdgeS001G013082F02AtanDown q11EdgeS001G013082F02AtanUp q11EdgeS001G013082F02AtanH0 q11EdgeS001G013082F02AtanP6 q11EdgeS001G013082F02AtanSeries
    q11EdgeS001G013082F02AtanDown_exact q11EdgeS001G013082F02AtanUp_exact q11EdgeS001G013082F02AtanH0_exact q11EdgeS001G013082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F02AtanDown = N3.frac (21052779283) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G013082F02AtanUp = N3.frac (5263194821) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G013082F02AtanH0 = N3.frac (8946402616672708240264587282154176484750238141599376291091167096026285200407564890667742957443526303717625472689916044291693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cd2872d6183d9bb4
  have hBridge7 : q11EdgeS001G013082F02AtanP6 = N3.frac (7580768740030282777797338292682958170386497774108320657676728630385200194658676911470240531812044666260561369722932497126961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_acafa64f43963636
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (21052779283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21052779283 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G013082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (21052779283 : Int) * (8946402616672708240264587282154176484750238141599376291091167096026285200407564890667742957443526303717625472689916044291693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (188346639665664182432145689572280722310075578976779769666805500103513448690589885286728018970836221209371991433399346780273464799396119 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanH0) = N3.frac (188346639665664182432145689572280722310075578976779769666805500103513448690589885286728018970836221209371991433399346780273464799396119) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21052779283 : Int) * (7580768740030282777797338292682958170386497774108320657676728630385200194658676911470240531812044666260561369722932497126961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (159596251079323550057043495980738372256668444441673266939857567420986506967917760537991104939159516399720995484453056725521941561548963 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanP6) = N3.frac (159596251079323550057043495980738372256668444441673266939857567420986506967917760537991104939159516399720995484453056725521941561548963) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (159596251079323550057043495980738372256668444441673266939857567420986506967917760537991104939159516399720995484453056725521941561548963 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (159596251079323550057043495980738372256668444441673266939857567420986506967917760537991104939159516399720995484453056725521941561548963 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanP6) / (13 : Rat)) = N3.frac (159596251079323550057043495980738372256668444441673266939857567420986506967917760537991104939159516399720995484453056725521941561548963) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((188346639665664182432145689572280722310075578976779769666805500103513448690589885286728018970836221209371991433399346780273464799396119 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (159596251079323550057043495980738372256668444441673266939857567420986506967917760537991104939159516399720995484453056725521941561548963 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2960062504483165869087212774893906275809873296426141859339523207988918706524840046152680270710521648719247477999377330189499711246381812019705045245892009345477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanH0) - ((q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanP6) / (13 : Rat))) = N3.frac (2960062504483165869087212774893906275809873296426141859339523207988918706524840046152680270710521648719247477999377330189499711246381812019705045245892009345477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((188346639665664182432145689572280722310075578976779769666805500103513448690589885286728018970836221209371991433399346780273464799396119 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (159596251079323550057043495980738372256668444441673266939857567420986506967917760537991104939159516399720995484453056725521941561548963 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2960062504483165869088318776913885988011768607853288376259261920308899502264733259094907707203809318799775756356605705638149777745089071702812912300913543659067 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanH0) + ((q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanP6) / (13 : Rat))) = N3.frac (2960062504483165869088318776913885988011768607853288376259261920308899502264733259094907707203809318799775756356605705638149777745089071702812912300913543659067) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5263194821 : Int) * 1099511627776 - (21052779283 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G013082F02AtanUp - q11EdgeS001G013082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2960062504483165869088318776913885988011768607853288376259261920308899502264733259094907707203809318799775756356605705638149777745089071702812912300913543659067 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2960062504623785032537302646976470035227801784095733979595605545799350227511058129070044049562128507212270752197500109750513539073414525767286453112535384636987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanH0) + ((q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G013082F02AtanUp - q11EdgeS001G013082F02AtanDown)) = N3.frac (2960062504623785032537302646976470035227801784095733979595605545799350227511058129070044049562128507212270752197500109750513539073414525767286453112535384636987) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G013082F02AtanSeries.lo = N3.frac (2960062504483165869087212774893906275809873296426141859339523207988918706524840046152680270710521648719247477999377330189499711246381812019705045245892009345477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be4dd946297bd12a
  have hBridge52 : q11EdgeS001G013082F02AtanSeries.hi = N3.frac (2960062504623785032537302646976470035227801784095733979595605545799350227511058129070044049562128507212270752197500109750513539073414525767286453112535384636987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52a2341054e46239
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2960062504483165869087212774893906275809873296426141859339523207988918706524840046152680270710521648719247477999377330189499711246381812019705045245892009345477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2960062504483165869087212774893906275809873296426141859339523207988918706524840046152680270710521648719247477999377330189499711246381812019705045245892009345477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanH0) - ((q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanP6) / (13 : Rat))) = q11EdgeS001G013082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2960062504623785032537302646976470035227801784095733979595605545799350227511058129070044049562128507212270752197500109750513539073414525767286453112535384636987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2960062504623785032537302646976470035227801784095733979595605545799350227511058129070044049562128507212270752197500109750513539073414525767286453112535384636987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanH0) + ((q11EdgeS001G013082F02AtanDown * q11EdgeS001G013082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G013082F02AtanUp - q11EdgeS001G013082F02AtanDown)) = q11EdgeS001G013082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8ce7b076353ed7e8 : q11EdgeS001G013082F02AtanShifted.lo = N3.frac (2960062504483165869087212774893906275809873296426141859339523207988918706524840046152680270710521648719247477999377330189499711246381812019705045245892009345477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ec075c1b029f58b : q11EdgeS001G013082F02AtanShifted.hi = N3.frac (2960062504623785032537302646976470035227801784095733979595605545799350227511058129070044049562128507212270752197500109750513539073414525767286453112535384636987) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F02AtanShifted_exact : atanS q11EdgeS001G013082F02AtanReduced = q11EdgeS001G013082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G013082F02AtanReduced q11EdgeS001G013082F02AtanRatio q11EdgeS001G013082F02AtanIndex q11EdgeS001G013082F02AtanSeries q11EdgeS001G013082F02AtanShifted
    q11EdgeS001G013082F02AtanIndex_exact q11EdgeS001G013082F02AtanRatio_exact q11EdgeS001G013082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F02AtanSeries.lo = N3.frac (2960062504483165869087212774893906275809873296426141859339523207988918706524840046152680270710521648719247477999377330189499711246381812019705045245892009345477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be4dd946297bd12a
  have hBridge5 : q11EdgeS001G013082F02AtanSeries.hi = N3.frac (2960062504623785032537302646976470035227801784095733979595605545799350227511058129070044049562128507212270752197500109750513539073414525767286453112535384636987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52a2341054e46239
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2960062504483165869087212774893906275809873296426141859339523207988918706524840046152680270710521648719247477999377330189499711246381812019705045245892009345477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2960062504483165869087212774893906275809873296426141859339523207988918706524840046152680270710521648719247477999377330189499711246381812019705045245892009345477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G013082F02AtanSeries.lo) = N3.frac (2960062504483165869087212774893906275809873296426141859339523207988918706524840046152680270710521648719247477999377330189499711246381812019705045245892009345477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2960062504623785032537302646976470035227801784095733979595605545799350227511058129070044049562128507212270752197500109750513539073414525767286453112535384636987 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2960062504623785032537302646976470035227801784095733979595605545799350227511058129070044049562128507212270752197500109750513539073414525767286453112535384636987 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G013082F02AtanSeries.hi) = N3.frac (2960062504623785032537302646976470035227801784095733979595605545799350227511058129070044049562128507212270752197500109750513539073414525767286453112535384636987) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G013082F02AtanShifted.lo = N3.frac (2960062504483165869087212774893906275809873296426141859339523207988918706524840046152680270710521648719247477999377330189499711246381812019705045245892009345477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ce7b076353ed7e8
  have hBridge17 : q11EdgeS001G013082F02AtanShifted.hi = N3.frac (2960062504623785032537302646976470035227801784095733979595605545799350227511058129070044049562128507212270752197500109750513539073414525767286453112535384636987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ec075c1b029f58b
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2960062504483165869087212774893906275809873296426141859339523207988918706524840046152680270710521648719247477999377330189499711246381812019705045245892009345477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2960062504483165869087212774893906275809873296426141859339523207988918706524840046152680270710521648719247477999377330189499711246381812019705045245892009345477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G013082F02AtanSeries.lo) = q11EdgeS001G013082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2960062504623785032537302646976470035227801784095733979595605545799350227511058129070044049562128507212270752197500109750513539073414525767286453112535384636987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2960062504623785032537302646976470035227801784095733979595605545799350227511058129070044049562128507212270752197500109750513539073414525767286453112535384636987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G013082F02AtanSeries.hi) = q11EdgeS001G013082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G013082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dc0186e8a9d379e1 : q11EdgeS001G013082F02AtanPositive.lo = N3.frac (4575815883979762177579804475256908616800395348337537846451602685240389095747999555049651562740162702322247803550295790738916236099731939143537635706900521317768124235735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e6c090eb06f77cbd : q11EdgeS001G013082F02AtanPositive.hi = N3.frac (4575815883982444275286087127131146097840326222044472689780762166680891634455764220638314583076160768283373654642293143923299525602707514626350265554241323812634562009648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F02AtanPositive_exact : atanP q11EdgeS001G013082F02AtanMagnitude = q11EdgeS001G013082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G013082F02AtanMagnitude q11EdgeS001G013082F02AtanReduced q11EdgeS001G013082F02AtanShifted q11EdgeS001G013082F02AtanPositive
    q11EdgeS001G013082F02AtanReduced_exact q11EdgeS001G013082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F02AtanMagnitude = N3.frac (383621953951105459109) (7345359631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt7 : (1 : Int) * 7345359631250000000 < (383621953951105459109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376276594319855459108 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G013082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G013082F02AtanShifted.lo = N3.frac (2960062504483165869087212774893906275809873296426141859339523207988918706524840046152680270710521648719247477999377330189499711246381812019705045245892009345477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ce7b076353ed7e8
  have hBridge24 : q11EdgeS001G013082F02AtanShifted.hi = N3.frac (2960062504623785032537302646976470035227801784095733979595605545799350227511058129070044049562128507212270752197500109750513539073414525767286453112535384636987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ec075c1b029f58b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2960062504623785032537302646976470035227801784095733979595605545799350227511058129070044049562128507212270752197500109750513539073414525767286453112535384636987 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4575815883979762177579804475256908616800395348337537846451602685240389095747999555049651562740162702322247803550295790738916236099731939143537635706900521317768124235735843057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082F02AtanShifted.hi) = N3.frac (4575815883979762177579804475256908616800395348337537846451602685240389095747999555049651562740162702322247803550295790738916236099731939143537635706900521317768124235735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2960062504483165869087212774893906275809873296426141859339523207988918706524840046152680270710521648719247477999377330189499711246381812019705045245892009345477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4575815883982444275286087127131146097840326222044472689780762166680891634455764220638314583076160768283373654642293143923299525602707514626350265554241323812634562009648905999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082F02AtanShifted.lo) = N3.frac (4575815883982444275286087127131146097840326222044472689780762166680891634455764220638314583076160768283373654642293143923299525602707514626350265554241323812634562009648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G013082F02AtanPositive.lo = N3.frac (4575815883979762177579804475256908616800395348337537846451602685240389095747999555049651562740162702322247803550295790738916236099731939143537635706900521317768124235735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc0186e8a9d379e1
  have hBridge46 : q11EdgeS001G013082F02AtanPositive.hi = N3.frac (4575815883982444275286087127131146097840326222044472689780762166680891634455764220638314583076160768283373654642293143923299525602707514626350265554241323812634562009648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6c090eb06f77cbd
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4575815883979762177579804475256908616800395348337537846451602685240389095747999555049651562740162702322247803550295790738916236099731939143537635706900521317768124235735843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4575815883979762177579804475256908616800395348337537846451602685240389095747999555049651562740162702322247803550295790738916236099731939143537635706900521317768124235735843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082F02AtanShifted.hi) = q11EdgeS001G013082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4575815883982444275286087127131146097840326222044472689780762166680891634455764220638314583076160768283373654642293143923299525602707514626350265554241323812634562009648905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4575815883982444275286087127131146097840326222044472689780762166680891634455764220638314583076160768283373654642293143923299525602707514626350265554241323812634562009648905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082F02AtanShifted.lo) = q11EdgeS001G013082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G013082F02AtanValue_exact : atanI q11EdgeS001G013082F02AtanArgument = q11EdgeS001G013082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G013082F02AtanArgument q11EdgeS001G013082F02AtanMagnitude q11EdgeS001G013082F02AtanPositive q11EdgeS001G013082F02AtanValue
    q11EdgeS001G013082F02AtanMagnitude_exact q11EdgeS001G013082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F02AtanArgument = N3.frac (383621953951105459109) (7345359631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt7 : (0 : Int) * 7345359631250000000 ≤ (383621953951105459109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383621953951105459109 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G013082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082F02AtanPositive.lo = N3.frac (4575815883979762177579804475256908616800395348337537846451602685240389095747999555049651562740162702322247803550295790738916236099731939143537635706900521317768124235735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc0186e8a9d379e1
  have hBridge10 : q11EdgeS001G013082F02AtanPositive.hi = N3.frac (4575815883982444275286087127131146097840326222044472689780762166680891634455764220638314583076160768283373654642293143923299525602707514626350265554241323812634562009648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6c090eb06f77cbd
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1706058619137 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4575815883979762177579804475256908616800395348337537846451602685240389095747999555049651562740162702322247803550295790738916236099731939143537635706900521317768124235735843057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 516561067314868575724701253111220180454911472223349279474213857956500438216977002627303237721530728353106234444381179585446491353435020563823106142218368960112748749737951232 rfl
  have hInt13 : (4575815883979762177579804475256908616800395348337537846451602685240389095747999555049651562740162702322247803550295790738916236099731939143537635706900521317768124235735843057 : Int) * 1099511627776 < ((1706058619137 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2432436531338765634970181344760763895777061347056847789371283335561306498963994303867034788454876326824127579286137688386757335068753130037920564363050469439887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G013082F02AtanPositive.lo) = N3.frac (1706058619137) 1099511627776 := root129_rdn_cert (1706058619137 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1706058619139 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4575815883982444275286087127131146097840326222044472689780762166680891634455764220638314583076160768283373654642293143923299525602707514626350265554241323812634562009648905999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 516561083550348869222608672243568308252747421358828615179724294473468532763176437302789166050426144931269347558710015723371659608918624223127571789668411065878453218101428223 rfl
  have hInt17 : (4575815883982444275286087127131146097840326222044472689780762166680891634455764220638314583076160768283373654642293143923299525602707514626350265554241323812634562009648905999 : Int) * 1099511627776 ≤ (1706058619139 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2432436515103285341472273925628415767979225397921368453665772899044338404417794869191548860125980910245964466171808852248832166813269526378616098715600427334121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G013082F02AtanPositive.hi) = N3.frac (1706058619139) 1099511627776 := root129_rup_cert (1706058619139 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G013082F02AtanValue.lo = N3.frac (1706058619137) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G013082F02AtanValue.hi = N3.frac (1706058619139) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1706058619137 : Int) * 1099511627776 = (1706058619137 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G013082F02AtanPositive.lo) = q11EdgeS001G013082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1706058619139 : Int) * 1099511627776 = (1706058619139 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G013082F02AtanPositive.hi) = q11EdgeS001G013082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G013082F02 : EV := ⟨⟨((1669678078043 : Rat) / 549755813888), ((417419519525 : Rat) / 137438953472)⟩, ⟨((54626709155 : Rat) / 34359738368), ((1748054692983 : Rat) / 1099511627776)⟩, ⟨((1706058619137 : Rat) / 1099511627776), ((1706058619139 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G013082F02AtU_exact : edge q11EdgeS001G013082F02U q11EdgeS001G013082Y = q11EdgeS001G013082F02 := by
  refine q11Edge082_exact q11EdgeS001G013082F02U q11EdgeS001G013082Y q11EdgeS001G013082F02LogArgument q11EdgeS001G013082F02AtanArgument q11EdgeS001G013082F02LogValue q11EdgeS001G013082F02AtanValue q11EdgeS001G013082F02
    q11EdgeS001G013082F02LogArgument_exact q11EdgeS001G013082F02AtanArgument_exact q11EdgeS001G013082F02LogValue_exact q11EdgeS001G013082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F02U = N3.frac (383621953951105459109) (78256693740363205000) := rfl
  have hBridge5 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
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
  have hInt17 : 0 < (78256693740363205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78256693740363204999 rfl
  have hInt18 : (0 : Int) * 78256693740363205000 ≤ (383621953951105459109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383621953951105459109 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G013082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15651338748072641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15651338748072640 rfl
  have hInt22 : (0 : Int) * 15651338748072641 ≤ (1469071926250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1469071926250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G013082F02LogValue.lo = N3.frac (54626709155) (17179869184) := rfl
  have hBridge25 : q11EdgeS001G013082F02LogValue.hi = N3.frac (1748054692983) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (54626709155 : Int) * (34359738368 : Int) = (54626709155 : Int) * 2 * 17179869184 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F02LogValue.lo) = N3.frac (54626709155) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1748054692983 : Int) * (1099511627776 : Int) = (1748054692983 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F02LogValue.hi) = N3.frac (1748054692983) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G013082F02AtanValue.lo = N3.frac (1706058619137) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G013082F02AtanValue.hi = N3.frac (1706058619139) (1099511627776) := rfl
  have hInt38 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((54626709155 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (20266970787 : Int) * 34359738368 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F02LogValue.lo) - (1 : Rat)) = N3.frac (20266970787) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2688879522463583045093949440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (383621953951105459109 : Int) * (20266970787 : Int) * (2688879522463583045093949440000 : Int) = (7774854933978913566118326048783 : Int) * 78256693740363205000 * 34359738368 := rfl
  have hBridge47 : (q11EdgeS001G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F02LogValue.lo) - (1 : Rat))) = N3.frac (7774854933978913566118326048783) (2688879522463583045093949440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1469071926250000 : Int) * (1706058619137 : Int) * (1075551808985433218037579776 : Int) = (156645176369437981415390625 : Int) * 15651338748072641 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G013082Y * q11EdgeS001G013082F02AtanValue.lo) = N3.frac (156645176369437981415390625) (1075551808985433218037579776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2688879522463583045093949440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2688879522463583045093949440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7774854933978913566118326048783 : Int) * 1075551808985433218037579776 + (156645176369437981415390625 : Int) * 2688879522463583045093949440000) * (2688879522463583045093949440000 : Int) = (8166467874902508519656802611283 : Int) * 2688879522463583045093949440000 * 1075551808985433218037579776 := rfl
  have hBridge57 : ((q11EdgeS001G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F02AtanValue.lo)) = N3.frac (8166467874902508519656802611283) (2688879522463583045093949440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1748054692983 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (648543065207 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F02LogValue.hi) - (1 : Rat)) = N3.frac (648543065207) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86044144718834657443006382080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (383621953951105459109 : Int) * (648543065207 : Int) * (86044144718834657443006382080000 : Int) = (248795357896148539056661859120563 : Int) * 78256693740363205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F02LogValue.hi) - (1 : Rat))) = N3.frac (248795357896148539056661859120563) (86044144718834657443006382080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1469071926250000 : Int) * (1706058619139 : Int) * (1075551808985433218037579776 : Int) = (156645176369621615406171875 : Int) * 15651338748072641 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G013082Y * q11EdgeS001G013082F02AtanValue.hi) = N3.frac (156645176369621615406171875) (1075551808985433218037579776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86044144718834657443006382080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86044144718834657443006382080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((248795357896148539056661859120563 : Int) * 1075551808985433218037579776 + (156645176369621615406171875 : Int) * 86044144718834657443006382080000) * (86044144718834657443006382080000 : Int) = (261326972005718268289155609120563 : Int) * 86044144718834657443006382080000 * 1075551808985433218037579776 := rfl
  have hBridge77 : ((q11EdgeS001G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F02AtanValue.hi)) = N3.frac (261326972005718268289155609120563) (86044144718834657443006382080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2688879522463583045093949440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3339356156086 : Int) * 2688879522463583045093949440000 ≤ (8166467874902508519656802611283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2118713369985329308466421956608 rfl
  have hInt80 : (8166467874902508519656802611283 : Int) * 1099511627776 < ((3339356156086 : Int)+1) * 2688879522463583045093949440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 570166152478253736627527483391 rfl
  have hBridge81 : (rdn ((q11EdgeS001G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F02AtanValue.lo))) = N3.frac (3339356156086) 1099511627776 := root129_rdn_cert (3339356156086 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86044144718834657443006382080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3339356156200 : Int)-1) * 86044144718834657443006382080000 < (261326972005718268289155609120563 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62289469166688455416661449637887 rfl
  have hInt84 : (261326972005718268289155609120563 : Int) * 1099511627776 ≤ (3339356156200 : Int) * 86044144718834657443006382080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23754675552146202026344932442112 rfl
  have hBridge85 : (rup ((q11EdgeS001G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F02AtanValue.hi))) = N3.frac (3339356156200) 1099511627776 := root129_rup_cert (3339356156200 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G013082F02.g.lo = N3.frac (1669678078043) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3339356156086 : Int) * 549755813888 = (1669678078043 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F02AtanValue.lo))) = q11EdgeS001G013082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G013082F02.g.hi = N3.frac (417419519525) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3339356156200 : Int) * 137438953472 = (417419519525 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F02AtanValue.hi))) = q11EdgeS001G013082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G013082F02.l.lo = N3.frac (54626709155) (34359738368) := rfl
  have hInt97 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (54626709155 : Int) * 34359738368 = (54626709155 : Int) * 34359738368 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F02LogValue.lo) = q11EdgeS001G013082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G013082F02.l.hi = N3.frac (1748054692983) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1748054692983 : Int) * 1099511627776 = (1748054692983 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F02LogValue.hi) = q11EdgeS001G013082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G013082F02.a.lo = N3.frac (1706058619137) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1706058619137 : Int) * 1099511627776 = (1706058619137 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G013082F02AtanValue.lo = q11EdgeS001G013082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G013082F02.a.hi = N3.frac (1706058619139) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1706058619139 : Int) * 1099511627776 = (1706058619139 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G013082F02AtanValue.hi = q11EdgeS001G013082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G013082F02_exact : edge (q11EdgeS001G013082X + frequencyEdge 2) q11EdgeS001G013082Y = q11EdgeS001G013082F02 := by
  rw [q11EdgeS001G013082F02U_exact]
  exact q11EdgeS001G013082F02AtU_exact

end Li2Lean.P0.Q11Data
end
