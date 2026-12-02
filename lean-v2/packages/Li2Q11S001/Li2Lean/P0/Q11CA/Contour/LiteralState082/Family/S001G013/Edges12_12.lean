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
def q11EdgeS001G013082F03U : Rat := ((461878647691468664109 : Rat) / 78256693740363205000)
def q11EdgeS001G013082F03LogArgument : Rat := ((213385839501412228657230236990685064763881 : Rat) / 6124110115173001632499805317872025000000)
def q11EdgeS001G013082F03AtanArgument : Rat := ((461878647691468664109 : Rat) / 7345359631250000000)
theorem q11EdgeS001G013082F03U_exact : q11EdgeS001G013082X + frequencyEdge 3 = q11EdgeS001G013082F03U := by
  have hBridge1 : q11EdgeS001G013082X = N3.frac (187980219600197446609) (78256693740363205000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187980219600197446609 : Int) * 2 + (7 : Int) * 78256693740363205000) * (78256693740363205000 : Int) = (461878647691468664109 : Int) * 78256693740363205000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G013082X + frequencyEdge 3) = N3.frac (461878647691468664109) (78256693740363205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G013082F03U = N3.frac (461878647691468664109) (78256693740363205000) := rfl
  have hInt9 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (461878647691468664109 : Int) * 78256693740363205000 = (461878647691468664109 : Int) * 78256693740363205000 := rfl
  have hBridge12 : (q11EdgeS001G013082X + frequencyEdge 3) = q11EdgeS001G013082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G013082F03LogArgument_exact : q11EdgeS001G013082F03U ^ 2 + q11EdgeS001G013082Y ^ 2 = q11EdgeS001G013082F03LogArgument := by
  have hBridge1 : q11EdgeS001G013082F03U = N3.frac (461878647691468664109) (78256693740363205000) := rfl
  have hInt2 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461878647691468664109 : Int) * (461878647691468664109 : Int) * (6124110115173001632499805317872025000000 : Int) = (213331885193299831521253674490685064763881 : Int) * 78256693740363205000 * 78256693740363205000 := rfl
  have hBridge6 : (q11EdgeS001G013082F03U * q11EdgeS001G013082F03U) = N3.frac (213331885193299831521253674490685064763881) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F03U ^ 2) = (q11EdgeS001G013082F03U * q11EdgeS001G013082F03U) := pow_two q11EdgeS001G013082F03U
  have hBridge8 : (q11EdgeS001G013082F03U ^ 2) = N3.frac (213331885193299831521253674490685064763881) (6124110115173001632499805317872025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((213331885193299831521253674490685064763881 : Int) * 244964404606920065299992212714881 + (2158172324495885439062500000000 : Int) * 6124110115173001632499805317872025000000) * (6124110115173001632499805317872025000000 : Int) = (213385839501412228657230236990685064763881 : Int) * 6124110115173001632499805317872025000000 * 244964404606920065299992212714881 := rfl
  have hBridge21 : ((q11EdgeS001G013082F03U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = N3.frac (213385839501412228657230236990685064763881) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G013082F03LogArgument = N3.frac (213385839501412228657230236990685064763881) (6124110115173001632499805317872025000000) := rfl
  have hInt23 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213385839501412228657230236990685064763881 : Int) * 6124110115173001632499805317872025000000 = (213385839501412228657230236990685064763881 : Int) * 6124110115173001632499805317872025000000 := rfl
  have hBridge26 : ((q11EdgeS001G013082F03U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = q11EdgeS001G013082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G013082F03AtanArgument_exact : q11EdgeS001G013082F03U / q11EdgeS001G013082Y = q11EdgeS001G013082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G013082F03U = N3.frac (461878647691468664109) (78256693740363205000) := rfl
  have hBridge2 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1469071926250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (461878647691468664109 : Int) * 15651338748072641 * (7345359631250000000 : Int) = (461878647691468664109 : Int) * 78256693740363205000 * (1469071926250000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G013082F03U / q11EdgeS001G013082Y) = N3.frac (461878647691468664109) (7345359631250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G013082F03AtanArgument = N3.frac (461878647691468664109) (7345359631250000000) := rfl
  have hInt10 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (461878647691468664109 : Int) * 7345359631250000000 = (461878647691468664109 : Int) * 7345359631250000000 := rfl
  have hBridge13 : (q11EdgeS001G013082F03U / q11EdgeS001G013082Y) = q11EdgeS001G013082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G013082F03LogK : Int := 5
def q11EdgeS001G013082F03LogDown : Rat := ((1197215836883 : Rat) / 1099511627776)
def q11EdgeS001G013082F03LogUp : Rat := ((299303959221 : Rat) / 274877906944)
def q11EdgeS001G013082F03LogY : Rat := ((97704209107 : Rat) / 2296727464659)
theorem q11EdgeS001G013082F03LogK_exact : logRed q11EdgeS001G013082F03LogArgument = q11EdgeS001G013082F03LogK := by
  have hBridge1 : q11EdgeS001G013082F03LogArgument = N3.frac (213385839501412228657230236990685064763881) (6124110115173001632499805317872025000000) := rfl
  have hInt2 : (6124110115173001632499805317872025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1152987797671110153251071836606943621479 : Int) * 213385839501412228657230236990685064763881 + (40174207274844871713223239520238117328247 : Int) * 6124110115173001632499805317872025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G013082F03LogArgument.num = (213385839501412228657230236990685064763881 : Int) ∧ q11EdgeS001G013082F03LogArgument.den = (6124110115173001632499805317872025000000 : Nat) := N3.canonical hInt2 (-1152987797671110153251071836606943621479) (40174207274844871713223239520238117328247) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 213385839501412228657230236990685064763881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (213385839501412228657230236990685064763881 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 213385839501412228657230236990685064763881 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6124110115173001632499805317872025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6124110115173001632499805317872025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6124110115173001632499805317872025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195971523685536052239993770171904800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (213385839501412228657230236990685064763881 : Int) * 1 * (195971523685536052239993770171904800000000 : Int) = (213385839501412228657230236990685064763881 : Int) * 6124110115173001632499805317872025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G013082F03LogArgument / pow2z (5 : Int)) = N3.frac (213385839501412228657230236990685064763881) (195971523685536052239993770171904800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (195971523685536052239993770171904800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195971523685536052239993770171904799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (213385839501412228657230236990685064763881 : Int) * 3 ≤ (4 : Int) * 195971523685536052239993770171904800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143728576237907522988284369715564005708357 rfl
  have hBridge42 : (q11EdgeS001G013082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (195971523685536052239993770171904800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195971523685536052239993770171904799999999 rfl
  have hInt45 : (2 : Int) * 195971523685536052239993770171904800000000 ≤ (213385839501412228657230236990685064763881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 248214471133164581491703170628245594291643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G013082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G013082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G013082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 213385839501412228657230236990685064763881 : Int) - (Nat.log2 6124110115173001632499805317872025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G013082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G013082F03LogDown_exact : rdn (q11EdgeS001G013082F03LogArgument / pow2z q11EdgeS001G013082F03LogK) = q11EdgeS001G013082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G013082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G013082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F03LogArgument = N3.frac (213385839501412228657230236990685064763881) (6124110115173001632499805317872025000000) := rfl
  have hInt10 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195971523685536052239993770171904800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213385839501412228657230236990685064763881 : Int) * 1 * (195971523685536052239993770171904800000000 : Int) = (213385839501412228657230236990685064763881 : Int) * 6124110115173001632499805317872025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F03LogArgument / pow2z q11EdgeS001G013082F03LogK) = N3.frac (213385839501412228657230236990685064763881) (195971523685536052239993770171904800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195971523685536052239993770171904800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1197215836883 : Int) * 195971523685536052239993770171904800000000 ≤ (213385839501412228657230236990685064763881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130338476730984306171015401702041001158656 rfl
  have hInt18 : (213385839501412228657230236990685064763881 : Int) * 1099511627776 < ((1197215836883 : Int)+1) * 195971523685536052239993770171904800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65633046954551746068978368469863798841343 rfl
  have hBridge19 : (rdn (q11EdgeS001G013082F03LogArgument / pow2z q11EdgeS001G013082F03LogK)) = N3.frac (1197215836883) 1099511627776 := root129_rdn_cert (1197215836883 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082F03LogDown = N3.frac (1197215836883) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197215836883 : Int) * 1099511627776 = (1197215836883 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G013082F03LogArgument / pow2z q11EdgeS001G013082F03LogK)) = q11EdgeS001G013082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082F03LogUp_exact : rup (q11EdgeS001G013082F03LogArgument / pow2z q11EdgeS001G013082F03LogK) = q11EdgeS001G013082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G013082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G013082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F03LogArgument = N3.frac (213385839501412228657230236990685064763881) (6124110115173001632499805317872025000000) := rfl
  have hInt10 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195971523685536052239993770171904800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213385839501412228657230236990685064763881 : Int) * 1 * (195971523685536052239993770171904800000000 : Int) = (213385839501412228657230236990685064763881 : Int) * 6124110115173001632499805317872025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F03LogArgument / pow2z q11EdgeS001G013082F03LogK) = N3.frac (213385839501412228657230236990685064763881) (195971523685536052239993770171904800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195971523685536052239993770171904800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1197215836884 : Int)-1) * 195971523685536052239993770171904800000000 < (213385839501412228657230236990685064763881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130338476730984306171015401702041001158655 rfl
  have hInt18 : (213385839501412228657230236990685064763881 : Int) * 1099511627776 ≤ (1197215836884 : Int) * 195971523685536052239993770171904800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65633046954551746068978368469863798841344 rfl
  have hBridge19 : (rup (q11EdgeS001G013082F03LogArgument / pow2z q11EdgeS001G013082F03LogK)) = N3.frac (1197215836884) 1099511627776 := root129_rup_cert (1197215836884 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082F03LogUp = N3.frac (299303959221) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197215836884 : Int) * 274877906944 = (299303959221 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G013082F03LogArgument / pow2z q11EdgeS001G013082F03LogK)) = q11EdgeS001G013082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082F03LogY_exact : logCoordinate q11EdgeS001G013082F03LogDown = q11EdgeS001G013082F03LogY := by
  have hBridge1 : q11EdgeS001G013082F03LogDown = N3.frac (1197215836883) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1197215836883 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (97704209107 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G013082F03LogDown - (1 : Rat)) = N3.frac (97704209107) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1197215836883 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2296727464659 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G013082F03LogDown + (1 : Rat)) = N3.frac (2296727464659) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97704209107 : Int) * 1099511627776 * (2296727464659 : Int) = (97704209107 : Int) * 1099511627776 * (2296727464659 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G013082F03LogDown - (1 : Rat)) / (q11EdgeS001G013082F03LogDown + (1 : Rat))) = N3.frac (97704209107) (2296727464659) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G013082F03LogDown = ((q11EdgeS001G013082F03LogDown - (1 : Rat)) / (q11EdgeS001G013082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G013082F03LogDown = N3.frac (97704209107) (2296727464659) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G013082F03LogY = N3.frac (97704209107) (2296727464659) := rfl
  have hInt23 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97704209107 : Int) * 2296727464659 = (97704209107 : Int) * 2296727464659 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G013082F03LogDown = q11EdgeS001G013082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G013082F03LogH0 : Rat := ((524440593238453974463393314806240614448222754852149458719167124039118484919774156706834827655408520483472660289692902347449124 : Rat) / 524124079621902235543860352052244855306384384260690501532787046753725622936622167445772124297726926805971284987768401524209795)
def q11EdgeS001G013082F03LogH1 : Rat := ((33156284016859615608519011653459419698582615870384314889150147129015118695436974953383659673097392121 : Rat) / 99360824165959246742159051531948239256201353764563436729725349988524563988682726863486913887923085195)
def q11EdgeS001G013082F03LogH2 : Rat := ((3772142320668534057909707667226731887719750296015498828293494641798549715744 : Rat) / 18836328577119839192569168778347599842497294028258817774570038658943431008595)
def q11EdgeS001G013082F03LogH3 : Rat := ((102169448688166648003756286052908048206249007362445 : Rat) / 714179410735559359938727132446918595237970082747999)
def q11EdgeS001G013082F03LogH4 : Rat := ((2152238612163094758129116 : Rat) / 19341509172036179677949697)
def q11EdgeS001G013082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082F03LogP1 : Rat := ((9546112477224381737449 : Rat) / 5274957046918958093986281)
def q11EdgeS001G013082F03LogP2 : Rat := ((91128263427819022135996021266446631969027601 : Rat) / 27825171846839975062547810355074750463817016210961)
def q11EdgeS001G013082F03LogP3 : Rat := ((869920652536093474189015006021590513310077908111122358067416329849 : Rat) / 146776586315219526175863652818292985785693200220198580061584716822935826041)
def q11EdgeS001G013082F03LogP4 : Rat := ((8304360395369977914252850087244537153775226965044575685924549637989683203938953499815201 : Rat) / 774240188306175948640200401547648617580789769594000805686171558352139459652073196338859069256543521)
def q11EdgeS001G013082F03LogP5 : Rat := ((79274358385609346012379348570228426317019822264016785532606193661959879412093948643745622847182231100801162249 : Rat) / 4084083737313523913328781964043466404984813383849536375580158805873186672233419486590432137384885143942633389515078453435401)
def q11EdgeS001G013082F03LogP6 : Rat := ((756761941708822673486302423620219989299652731062675008309618334775419709704174597365273483135525180585694838869598289414309168362801 : Rat) / 21543366290349087884625154806852636197690933743045378398757934706513491310096924108827954165826471697611944275611080396871638503144152493783013733681)
theorem q11EdgeS001G013082F03LogH6_exact : hsum (q11EdgeS001G013082F03LogY ^ 2) 6 0 = q11EdgeS001G013082F03LogH6 := by
  have hBridge1 : q11EdgeS001G013082F03LogY = N3.frac (97704209107) (2296727464659) := rfl
  have hInt2 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97704209107 : Int) * (97704209107 : Int) * (5274957046918958093986281 : Int) = (9546112477224381737449 : Int) * 2296727464659 * 2296727464659 := rfl
  have hBridge6 : (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) = N3.frac (9546112477224381737449) (5274957046918958093986281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F03LogY ^ 2) = (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) := pow_two q11EdgeS001G013082F03LogY
  have hBridge8 : (q11EdgeS001G013082F03LogY ^ 2) = N3.frac (9546112477224381737449) (5274957046918958093986281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G013082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G013082F03LogH5_exact : hsum (q11EdgeS001G013082F03LogY ^ 2) 5 1 = q11EdgeS001G013082F03LogH5 := by
  have hBridge1 : q11EdgeS001G013082F03LogY = N3.frac (97704209107) (2296727464659) := rfl
  have hInt2 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97704209107 : Int) * (97704209107 : Int) * (5274957046918958093986281 : Int) = (9546112477224381737449 : Int) * 2296727464659 * 2296727464659 := rfl
  have hBridge6 : (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) = N3.frac (9546112477224381737449) (5274957046918958093986281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F03LogY ^ 2) = (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) := pow_two q11EdgeS001G013082F03LogY
  have hBridge8 : (q11EdgeS001G013082F03LogY ^ 2) = N3.frac (9546112477224381737449) (5274957046918958093986281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9546112477224381737449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5274957046918958093986281 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G013082F03LogY ^ 2) * q11EdgeS001G013082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082F03LogY ^ 2) * q11EdgeS001G013082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082F03LogY ^ 2) * q11EdgeS001G013082F03LogH6)) = q11EdgeS001G013082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F03LogY ^ 2) 5 0 q11EdgeS001G013082F03LogH6 q11EdgeS001G013082F03LogH5 q11EdgeS001G013082F03LogH6_exact hBridge32
theorem q11EdgeS001G013082F03LogH4_exact : hsum (q11EdgeS001G013082F03LogY ^ 2) 4 2 = q11EdgeS001G013082F03LogH4 := by
  have hBridge1 : q11EdgeS001G013082F03LogY = N3.frac (97704209107) (2296727464659) := rfl
  have hInt2 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97704209107 : Int) * (97704209107 : Int) * (5274957046918958093986281 : Int) = (9546112477224381737449 : Int) * 2296727464659 * 2296727464659 := rfl
  have hBridge6 : (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) = N3.frac (9546112477224381737449) (5274957046918958093986281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F03LogY ^ 2) = (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) := pow_two q11EdgeS001G013082F03LogY
  have hBridge8 : (q11EdgeS001G013082F03LogY ^ 2) = N3.frac (9546112477224381737449) (5274957046918958093986281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F03LogH4 = N3.frac (2152238612163094758129116) (19341509172036179677949697) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58024527516108539033849091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9546112477224381737449 : Int) * (1 : Int) * (58024527516108539033849091 : Int) = (9546112477224381737449 : Int) * 5274957046918958093986281 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G013082F03LogY ^ 2) * q11EdgeS001G013082F03LogH5) = N3.frac (9546112477224381737449) (58024527516108539033849091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58024527516108539033849091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19341509172036179677949697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58024527516108539033849091 + (9546112477224381737449 : Int) * 9) * (19341509172036179677949697 : Int) = (2152238612163094758129116 : Int) * 9 * 58024527516108539033849091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082F03LogY ^ 2) * q11EdgeS001G013082F03LogH5)) = N3.frac (2152238612163094758129116) (19341509172036179677949697) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19341509172036179677949697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19341509172036179677949697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2152238612163094758129116 : Int) * 19341509172036179677949697 = (2152238612163094758129116 : Int) * 19341509172036179677949697 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082F03LogY ^ 2) * q11EdgeS001G013082F03LogH5)) = q11EdgeS001G013082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F03LogY ^ 2) 4 1 q11EdgeS001G013082F03LogH5 q11EdgeS001G013082F03LogH4 q11EdgeS001G013082F03LogH5_exact hBridge32
theorem q11EdgeS001G013082F03LogH3_exact : hsum (q11EdgeS001G013082F03LogY ^ 2) 3 3 = q11EdgeS001G013082F03LogH3 := by
  have hBridge1 : q11EdgeS001G013082F03LogY = N3.frac (97704209107) (2296727464659) := rfl
  have hInt2 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97704209107 : Int) * (97704209107 : Int) * (5274957046918958093986281 : Int) = (9546112477224381737449 : Int) * 2296727464659 * 2296727464659 := rfl
  have hBridge6 : (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) = N3.frac (9546112477224381737449) (5274957046918958093986281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F03LogY ^ 2) = (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) := pow_two q11EdgeS001G013082F03LogY
  have hBridge8 : (q11EdgeS001G013082F03LogY ^ 2) = N3.frac (9546112477224381737449) (5274957046918958093986281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F03LogH3 = N3.frac (102169448688166648003756286052908048206249007362445) (714179410735559359938727132446918595237970082747999) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F03LogH4 = N3.frac (2152238612163094758129116) (19341509172036179677949697) := rfl
  have hInt19 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19341509172036179677949697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102025630105079908562675304635274085033995726106857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9546112477224381737449 : Int) * (2152238612163094758129116 : Int) * (102025630105079908562675304635274085033995726106857 : Int) = (20545511869534205868711631090566167464754465084 : Int) * 5274957046918958093986281 * 19341509172036179677949697 := rfl
  have hBridge23 : ((q11EdgeS001G013082F03LogY ^ 2) * q11EdgeS001G013082F03LogH4) = N3.frac (20545511869534205868711631090566167464754465084) (102025630105079908562675304635274085033995726106857) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102025630105079908562675304635274085033995726106857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (714179410735559359938727132446918595237970082747999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 102025630105079908562675304635274085033995726106857 + (20545511869534205868711631090566167464754465084 : Int) * 7) * (714179410735559359938727132446918595237970082747999 : Int) = (102169448688166648003756286052908048206249007362445 : Int) * 7 * 102025630105079908562675304635274085033995726106857 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082F03LogY ^ 2) * q11EdgeS001G013082F03LogH4)) = N3.frac (102169448688166648003756286052908048206249007362445) (714179410735559359938727132446918595237970082747999) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (714179410735559359938727132446918595237970082747999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (714179410735559359938727132446918595237970082747999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102169448688166648003756286052908048206249007362445 : Int) * 714179410735559359938727132446918595237970082747999 = (102169448688166648003756286052908048206249007362445 : Int) * 714179410735559359938727132446918595237970082747999 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082F03LogY ^ 2) * q11EdgeS001G013082F03LogH4)) = q11EdgeS001G013082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F03LogY ^ 2) 3 2 q11EdgeS001G013082F03LogH4 q11EdgeS001G013082F03LogH3 q11EdgeS001G013082F03LogH4_exact hBridge32
theorem q11EdgeS001G013082F03LogH2_exact : hsum (q11EdgeS001G013082F03LogY ^ 2) 2 4 = q11EdgeS001G013082F03LogH2 := by
  have hBridge1 : q11EdgeS001G013082F03LogY = N3.frac (97704209107) (2296727464659) := rfl
  have hInt2 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97704209107 : Int) * (97704209107 : Int) * (5274957046918958093986281 : Int) = (9546112477224381737449 : Int) * 2296727464659 * 2296727464659 := rfl
  have hBridge6 : (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) = N3.frac (9546112477224381737449) (5274957046918958093986281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F03LogY ^ 2) = (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) := pow_two q11EdgeS001G013082F03LogY
  have hBridge8 : (q11EdgeS001G013082F03LogY ^ 2) = N3.frac (9546112477224381737449) (5274957046918958093986281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F03LogH2 = N3.frac (3772142320668534057909707667226731887719750296015498828293494641798549715744) (18836328577119839192569168778347599842497294028258817774570038658943431008595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F03LogH3 = N3.frac (102169448688166648003756286052908048206249007362445) (714179410735559359938727132446918595237970082747999) := rfl
  have hInt19 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (714179410735559359938727132446918595237970082747999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3767265715423967838513833755669519968499458805651763554914007731788686201719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9546112477224381737449 : Int) * (102169448688166648003756286052908048206249007362445 : Int) * (3767265715423967838513833755669519968499458805651763554914007731788686201719 : Int) = (975321048913243879174782311442383844058298072747054675897382001972702805 : Int) * 5274957046918958093986281 * 714179410735559359938727132446918595237970082747999 := rfl
  have hBridge23 : ((q11EdgeS001G013082F03LogY ^ 2) * q11EdgeS001G013082F03LogH3) = N3.frac (975321048913243879174782311442383844058298072747054675897382001972702805) (3767265715423967838513833755669519968499458805651763554914007731788686201719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3767265715423967838513833755669519968499458805651763554914007731788686201719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18836328577119839192569168778347599842497294028258817774570038658943431008595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3767265715423967838513833755669519968499458805651763554914007731788686201719 + (975321048913243879174782311442383844058298072747054675897382001972702805 : Int) * 5) * (18836328577119839192569168778347599842497294028258817774570038658943431008595 : Int) = (3772142320668534057909707667226731887719750296015498828293494641798549715744 : Int) * 5 * 3767265715423967838513833755669519968499458805651763554914007731788686201719 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082F03LogY ^ 2) * q11EdgeS001G013082F03LogH3)) = N3.frac (3772142320668534057909707667226731887719750296015498828293494641798549715744) (18836328577119839192569168778347599842497294028258817774570038658943431008595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18836328577119839192569168778347599842497294028258817774570038658943431008595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18836328577119839192569168778347599842497294028258817774570038658943431008595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3772142320668534057909707667226731887719750296015498828293494641798549715744 : Int) * 18836328577119839192569168778347599842497294028258817774570038658943431008595 = (3772142320668534057909707667226731887719750296015498828293494641798549715744 : Int) * 18836328577119839192569168778347599842497294028258817774570038658943431008595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082F03LogY ^ 2) * q11EdgeS001G013082F03LogH3)) = q11EdgeS001G013082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F03LogY ^ 2) 2 3 q11EdgeS001G013082F03LogH3 q11EdgeS001G013082F03LogH2 q11EdgeS001G013082F03LogH3_exact hBridge32
theorem q11EdgeS001G013082F03LogH1_exact : hsum (q11EdgeS001G013082F03LogY ^ 2) 1 5 = q11EdgeS001G013082F03LogH1 := by
  have hBridge1 : q11EdgeS001G013082F03LogY = N3.frac (97704209107) (2296727464659) := rfl
  have hInt2 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97704209107 : Int) * (97704209107 : Int) * (5274957046918958093986281 : Int) = (9546112477224381737449 : Int) * 2296727464659 * 2296727464659 := rfl
  have hBridge6 : (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) = N3.frac (9546112477224381737449) (5274957046918958093986281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F03LogY ^ 2) = (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) := pow_two q11EdgeS001G013082F03LogY
  have hBridge8 : (q11EdgeS001G013082F03LogY ^ 2) = N3.frac (9546112477224381737449) (5274957046918958093986281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F03LogH1 = N3.frac (33156284016859615608519011653459419698582615870384314889150147129015118695436974953383659673097392121) (99360824165959246742159051531948239256201353764563436729725349988524563988682726863486913887923085195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F03LogH2 = N3.frac (3772142320668534057909707667226731887719750296015498828293494641798549715744) (18836328577119839192569168778347599842497294028258817774570038658943431008595) := rfl
  have hInt19 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18836328577119839192569168778347599842497294028258817774570038658943431008595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99360824165959246742159051531948239256201353764563436729725349988524563988682726863486913887923085195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9546112477224381737449 : Int) * (3772142320668534057909707667226731887719750296015498828293494641798549715744 : Int) * (99360824165959246742159051531948239256201353764563436729725349988524563988682726863486913887923085195 : Int) = (36009294873200027799327809476673279848831282196502645908363799506930699209399332221355043789697056 : Int) * 5274957046918958093986281 * 18836328577119839192569168778347599842497294028258817774570038658943431008595 := rfl
  have hBridge23 : ((q11EdgeS001G013082F03LogY ^ 2) * q11EdgeS001G013082F03LogH2) = N3.frac (36009294873200027799327809476673279848831282196502645908363799506930699209399332221355043789697056) (99360824165959246742159051531948239256201353764563436729725349988524563988682726863486913887923085195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99360824165959246742159051531948239256201353764563436729725349988524563988682726863486913887923085195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99360824165959246742159051531948239256201353764563436729725349988524563988682726863486913887923085195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99360824165959246742159051531948239256201353764563436729725349988524563988682726863486913887923085195 + (36009294873200027799327809476673279848831282196502645908363799506930699209399332221355043789697056 : Int) * 3) * (99360824165959246742159051531948239256201353764563436729725349988524563988682726863486913887923085195 : Int) = (33156284016859615608519011653459419698582615870384314889150147129015118695436974953383659673097392121 : Int) * 3 * 99360824165959246742159051531948239256201353764563436729725349988524563988682726863486913887923085195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082F03LogY ^ 2) * q11EdgeS001G013082F03LogH2)) = N3.frac (33156284016859615608519011653459419698582615870384314889150147129015118695436974953383659673097392121) (99360824165959246742159051531948239256201353764563436729725349988524563988682726863486913887923085195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99360824165959246742159051531948239256201353764563436729725349988524563988682726863486913887923085195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99360824165959246742159051531948239256201353764563436729725349988524563988682726863486913887923085195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33156284016859615608519011653459419698582615870384314889150147129015118695436974953383659673097392121 : Int) * 99360824165959246742159051531948239256201353764563436729725349988524563988682726863486913887923085195 = (33156284016859615608519011653459419698582615870384314889150147129015118695436974953383659673097392121 : Int) * 99360824165959246742159051531948239256201353764563436729725349988524563988682726863486913887923085195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082F03LogY ^ 2) * q11EdgeS001G013082F03LogH2)) = q11EdgeS001G013082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F03LogY ^ 2) 1 4 q11EdgeS001G013082F03LogH2 q11EdgeS001G013082F03LogH1 q11EdgeS001G013082F03LogH2_exact hBridge32
theorem q11EdgeS001G013082F03LogH0_exact : hsum (q11EdgeS001G013082F03LogY ^ 2) 0 6 = q11EdgeS001G013082F03LogH0 := by
  have hBridge1 : q11EdgeS001G013082F03LogY = N3.frac (97704209107) (2296727464659) := rfl
  have hInt2 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97704209107 : Int) * (97704209107 : Int) * (5274957046918958093986281 : Int) = (9546112477224381737449 : Int) * 2296727464659 * 2296727464659 := rfl
  have hBridge6 : (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) = N3.frac (9546112477224381737449) (5274957046918958093986281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F03LogY ^ 2) = (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) := pow_two q11EdgeS001G013082F03LogY
  have hBridge8 : (q11EdgeS001G013082F03LogY ^ 2) = N3.frac (9546112477224381737449) (5274957046918958093986281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082F03LogH0 = N3.frac (524440593238453974463393314806240614448222754852149458719167124039118484919774156706834827655408520483472660289692902347449124) (524124079621902235543860352052244855306384384260690501532787046753725622936622167445772124297726926805971284987768401524209795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082F03LogH1 = N3.frac (33156284016859615608519011653459419698582615870384314889150147129015118695436974953383659673097392121) (99360824165959246742159051531948239256201353764563436729725349988524563988682726863486913887923085195) := rfl
  have hInt19 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99360824165959246742159051531948239256201353764563436729725349988524563988682726863486913887923085195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (524124079621902235543860352052244855306384384260690501532787046753725622936622167445772124297726926805971284987768401524209795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9546112477224381737449 : Int) * (33156284016859615608519011653459419698582615870384314889150147129015118695436974953383659673097392121 : Int) * (524124079621902235543860352052244855306384384260690501532787046753725622936622167445772124297726926805971284987768401524209795 : Int) = (316513616551738919532962753995759141838370591458957186380077285392861983151989261062703357681593677501375301924500823239329 : Int) * 5274957046918958093986281 * 99360824165959246742159051531948239256201353764563436729725349988524563988682726863486913887923085195 := rfl
  have hBridge23 : ((q11EdgeS001G013082F03LogY ^ 2) * q11EdgeS001G013082F03LogH1) = N3.frac (316513616551738919532962753995759141838370591458957186380077285392861983151989261062703357681593677501375301924500823239329) (524124079621902235543860352052244855306384384260690501532787046753725622936622167445772124297726926805971284987768401524209795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (524124079621902235543860352052244855306384384260690501532787046753725622936622167445772124297726926805971284987768401524209795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (524124079621902235543860352052244855306384384260690501532787046753725622936622167445772124297726926805971284987768401524209795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 524124079621902235543860352052244855306384384260690501532787046753725622936622167445772124297726926805971284987768401524209795 + (316513616551738919532962753995759141838370591458957186380077285392861983151989261062703357681593677501375301924500823239329 : Int) * 1) * (524124079621902235543860352052244855306384384260690501532787046753725622936622167445772124297726926805971284987768401524209795 : Int) = (524440593238453974463393314806240614448222754852149458719167124039118484919774156706834827655408520483472660289692902347449124 : Int) * 1 * 524124079621902235543860352052244855306384384260690501532787046753725622936622167445772124297726926805971284987768401524209795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082F03LogY ^ 2) * q11EdgeS001G013082F03LogH1)) = N3.frac (524440593238453974463393314806240614448222754852149458719167124039118484919774156706834827655408520483472660289692902347449124) (524124079621902235543860352052244855306384384260690501532787046753725622936622167445772124297726926805971284987768401524209795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (524124079621902235543860352052244855306384384260690501532787046753725622936622167445772124297726926805971284987768401524209795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (524124079621902235543860352052244855306384384260690501532787046753725622936622167445772124297726926805971284987768401524209795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (524440593238453974463393314806240614448222754852149458719167124039118484919774156706834827655408520483472660289692902347449124 : Int) * 524124079621902235543860352052244855306384384260690501532787046753725622936622167445772124297726926805971284987768401524209795 = (524440593238453974463393314806240614448222754852149458719167124039118484919774156706834827655408520483472660289692902347449124 : Int) * 524124079621902235543860352052244855306384384260690501532787046753725622936622167445772124297726926805971284987768401524209795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082F03LogY ^ 2) * q11EdgeS001G013082F03LogH1)) = q11EdgeS001G013082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082F03LogY ^ 2) 0 5 q11EdgeS001G013082F03LogH1 q11EdgeS001G013082F03LogH0 q11EdgeS001G013082F03LogH1_exact hBridge32
theorem q11EdgeS001G013082F03LogP0_exact : (q11EdgeS001G013082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G013082F03LogP0 := by
  have hBridge1 : q11EdgeS001G013082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G013082F03LogP1_exact : (q11EdgeS001G013082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G013082F03LogP1 := by
  have hBridge1 : q11EdgeS001G013082F03LogP1 = N3.frac (9546112477224381737449) (5274957046918958093986281) := rfl
  have hBridge2 : q11EdgeS001G013082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082F03LogY = N3.frac (97704209107) (2296727464659) := rfl
  have hInt4 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97704209107 : Int) * (97704209107 : Int) * (5274957046918958093986281 : Int) = (9546112477224381737449 : Int) * 2296727464659 * 2296727464659 := rfl
  have hBridge8 : (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) = N3.frac (9546112477224381737449) (5274957046918958093986281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F03LogY ^ 2) = (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) := pow_two q11EdgeS001G013082F03LogY
  have hBridge10 : (q11EdgeS001G013082F03LogY ^ 2) = N3.frac (9546112477224381737449) (5274957046918958093986281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9546112477224381737449 : Int) * (5274957046918958093986281 : Int) = (9546112477224381737449 : Int) * 1 * 5274957046918958093986281 := rfl
  have hBridge15 : (q11EdgeS001G013082F03LogP0 * (q11EdgeS001G013082F03LogY ^ 2)) = N3.frac (9546112477224381737449) (5274957046918958093986281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9546112477224381737449 : Int) * 5274957046918958093986281 = (9546112477224381737449 : Int) * 5274957046918958093986281 := rfl
  have hBridge19 : (q11EdgeS001G013082F03LogP0 * (q11EdgeS001G013082F03LogY ^ 2)) = q11EdgeS001G013082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F03LogY ^ 2) 0 q11EdgeS001G013082F03LogP0 q11EdgeS001G013082F03LogP1 q11EdgeS001G013082F03LogP0_exact hBridge19
theorem q11EdgeS001G013082F03LogP2_exact : (q11EdgeS001G013082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G013082F03LogP2 := by
  have hBridge1 : q11EdgeS001G013082F03LogP2 = N3.frac (91128263427819022135996021266446631969027601) (27825171846839975062547810355074750463817016210961) := rfl
  have hBridge2 : q11EdgeS001G013082F03LogP1 = N3.frac (9546112477224381737449) (5274957046918958093986281) := rfl
  have hBridge3 : q11EdgeS001G013082F03LogY = N3.frac (97704209107) (2296727464659) := rfl
  have hInt4 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97704209107 : Int) * (97704209107 : Int) * (5274957046918958093986281 : Int) = (9546112477224381737449 : Int) * 2296727464659 * 2296727464659 := rfl
  have hBridge8 : (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) = N3.frac (9546112477224381737449) (5274957046918958093986281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F03LogY ^ 2) = (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) := pow_two q11EdgeS001G013082F03LogY
  have hBridge10 : (q11EdgeS001G013082F03LogY ^ 2) = N3.frac (9546112477224381737449) (5274957046918958093986281) := hBridge9.trans hBridge8
  have hInt11 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27825171846839975062547810355074750463817016210961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9546112477224381737449 : Int) * (9546112477224381737449 : Int) * (27825171846839975062547810355074750463817016210961 : Int) = (91128263427819022135996021266446631969027601 : Int) * 5274957046918958093986281 * 5274957046918958093986281 := rfl
  have hBridge15 : (q11EdgeS001G013082F03LogP1 * (q11EdgeS001G013082F03LogY ^ 2)) = N3.frac (91128263427819022135996021266446631969027601) (27825171846839975062547810355074750463817016210961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27825171846839975062547810355074750463817016210961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27825171846839975062547810355074750463817016210961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91128263427819022135996021266446631969027601 : Int) * 27825171846839975062547810355074750463817016210961 = (91128263427819022135996021266446631969027601 : Int) * 27825171846839975062547810355074750463817016210961 := rfl
  have hBridge19 : (q11EdgeS001G013082F03LogP1 * (q11EdgeS001G013082F03LogY ^ 2)) = q11EdgeS001G013082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F03LogY ^ 2) 1 q11EdgeS001G013082F03LogP1 q11EdgeS001G013082F03LogP2 q11EdgeS001G013082F03LogP1_exact hBridge19
theorem q11EdgeS001G013082F03LogP3_exact : (q11EdgeS001G013082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G013082F03LogP3 := by
  have hBridge1 : q11EdgeS001G013082F03LogP3 = N3.frac (869920652536093474189015006021590513310077908111122358067416329849) (146776586315219526175863652818292985785693200220198580061584716822935826041) := rfl
  have hBridge2 : q11EdgeS001G013082F03LogP2 = N3.frac (91128263427819022135996021266446631969027601) (27825171846839975062547810355074750463817016210961) := rfl
  have hBridge3 : q11EdgeS001G013082F03LogY = N3.frac (97704209107) (2296727464659) := rfl
  have hInt4 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97704209107 : Int) * (97704209107 : Int) * (5274957046918958093986281 : Int) = (9546112477224381737449 : Int) * 2296727464659 * 2296727464659 := rfl
  have hBridge8 : (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) = N3.frac (9546112477224381737449) (5274957046918958093986281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F03LogY ^ 2) = (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) := pow_two q11EdgeS001G013082F03LogY
  have hBridge10 : (q11EdgeS001G013082F03LogY ^ 2) = N3.frac (9546112477224381737449) (5274957046918958093986281) := hBridge9.trans hBridge8
  have hInt11 : (27825171846839975062547810355074750463817016210961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146776586315219526175863652818292985785693200220198580061584716822935826041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91128263427819022135996021266446631969027601 : Int) * (9546112477224381737449 : Int) * (146776586315219526175863652818292985785693200220198580061584716822935826041 : Int) = (869920652536093474189015006021590513310077908111122358067416329849 : Int) * 27825171846839975062547810355074750463817016210961 * 5274957046918958093986281 := rfl
  have hBridge15 : (q11EdgeS001G013082F03LogP2 * (q11EdgeS001G013082F03LogY ^ 2)) = N3.frac (869920652536093474189015006021590513310077908111122358067416329849) (146776586315219526175863652818292985785693200220198580061584716822935826041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146776586315219526175863652818292985785693200220198580061584716822935826041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146776586315219526175863652818292985785693200220198580061584716822935826041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (869920652536093474189015006021590513310077908111122358067416329849 : Int) * 146776586315219526175863652818292985785693200220198580061584716822935826041 = (869920652536093474189015006021590513310077908111122358067416329849 : Int) * 146776586315219526175863652818292985785693200220198580061584716822935826041 := rfl
  have hBridge19 : (q11EdgeS001G013082F03LogP2 * (q11EdgeS001G013082F03LogY ^ 2)) = q11EdgeS001G013082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F03LogY ^ 2) 2 q11EdgeS001G013082F03LogP2 q11EdgeS001G013082F03LogP3 q11EdgeS001G013082F03LogP2_exact hBridge19
theorem q11EdgeS001G013082F03LogP4_exact : (q11EdgeS001G013082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G013082F03LogP4 := by
  have hBridge1 : q11EdgeS001G013082F03LogP4 = N3.frac (8304360395369977914252850087244537153775226965044575685924549637989683203938953499815201) (774240188306175948640200401547648617580789769594000805686171558352139459652073196338859069256543521) := rfl
  have hBridge2 : q11EdgeS001G013082F03LogP3 = N3.frac (869920652536093474189015006021590513310077908111122358067416329849) (146776586315219526175863652818292985785693200220198580061584716822935826041) := rfl
  have hBridge3 : q11EdgeS001G013082F03LogY = N3.frac (97704209107) (2296727464659) := rfl
  have hInt4 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97704209107 : Int) * (97704209107 : Int) * (5274957046918958093986281 : Int) = (9546112477224381737449 : Int) * 2296727464659 * 2296727464659 := rfl
  have hBridge8 : (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) = N3.frac (9546112477224381737449) (5274957046918958093986281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F03LogY ^ 2) = (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) := pow_two q11EdgeS001G013082F03LogY
  have hBridge10 : (q11EdgeS001G013082F03LogY ^ 2) = N3.frac (9546112477224381737449) (5274957046918958093986281) := hBridge9.trans hBridge8
  have hInt11 : (146776586315219526175863652818292985785693200220198580061584716822935826041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (774240188306175948640200401547648617580789769594000805686171558352139459652073196338859069256543521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (869920652536093474189015006021590513310077908111122358067416329849 : Int) * (9546112477224381737449 : Int) * (774240188306175948640200401547648617580789769594000805686171558352139459652073196338859069256543521 : Int) = (8304360395369977914252850087244537153775226965044575685924549637989683203938953499815201 : Int) * 146776586315219526175863652818292985785693200220198580061584716822935826041 * 5274957046918958093986281 := rfl
  have hBridge15 : (q11EdgeS001G013082F03LogP3 * (q11EdgeS001G013082F03LogY ^ 2)) = N3.frac (8304360395369977914252850087244537153775226965044575685924549637989683203938953499815201) (774240188306175948640200401547648617580789769594000805686171558352139459652073196338859069256543521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (774240188306175948640200401547648617580789769594000805686171558352139459652073196338859069256543521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (774240188306175948640200401547648617580789769594000805686171558352139459652073196338859069256543521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8304360395369977914252850087244537153775226965044575685924549637989683203938953499815201 : Int) * 774240188306175948640200401547648617580789769594000805686171558352139459652073196338859069256543521 = (8304360395369977914252850087244537153775226965044575685924549637989683203938953499815201 : Int) * 774240188306175948640200401547648617580789769594000805686171558352139459652073196338859069256543521 := rfl
  have hBridge19 : (q11EdgeS001G013082F03LogP3 * (q11EdgeS001G013082F03LogY ^ 2)) = q11EdgeS001G013082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F03LogY ^ 2) 3 q11EdgeS001G013082F03LogP3 q11EdgeS001G013082F03LogP4 q11EdgeS001G013082F03LogP3_exact hBridge19
theorem q11EdgeS001G013082F03LogP5_exact : (q11EdgeS001G013082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G013082F03LogP5 := by
  have hBridge1 : q11EdgeS001G013082F03LogP5 = N3.frac (79274358385609346012379348570228426317019822264016785532606193661959879412093948643745622847182231100801162249) (4084083737313523913328781964043466404984813383849536375580158805873186672233419486590432137384885143942633389515078453435401) := rfl
  have hBridge2 : q11EdgeS001G013082F03LogP4 = N3.frac (8304360395369977914252850087244537153775226965044575685924549637989683203938953499815201) (774240188306175948640200401547648617580789769594000805686171558352139459652073196338859069256543521) := rfl
  have hBridge3 : q11EdgeS001G013082F03LogY = N3.frac (97704209107) (2296727464659) := rfl
  have hInt4 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97704209107 : Int) * (97704209107 : Int) * (5274957046918958093986281 : Int) = (9546112477224381737449 : Int) * 2296727464659 * 2296727464659 := rfl
  have hBridge8 : (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) = N3.frac (9546112477224381737449) (5274957046918958093986281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F03LogY ^ 2) = (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) := pow_two q11EdgeS001G013082F03LogY
  have hBridge10 : (q11EdgeS001G013082F03LogY ^ 2) = N3.frac (9546112477224381737449) (5274957046918958093986281) := hBridge9.trans hBridge8
  have hInt11 : (774240188306175948640200401547648617580789769594000805686171558352139459652073196338859069256543521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4084083737313523913328781964043466404984813383849536375580158805873186672233419486590432137384885143942633389515078453435401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8304360395369977914252850087244537153775226965044575685924549637989683203938953499815201 : Int) * (9546112477224381737449 : Int) * (4084083737313523913328781964043466404984813383849536375580158805873186672233419486590432137384885143942633389515078453435401 : Int) = (79274358385609346012379348570228426317019822264016785532606193661959879412093948643745622847182231100801162249 : Int) * 774240188306175948640200401547648617580789769594000805686171558352139459652073196338859069256543521 * 5274957046918958093986281 := rfl
  have hBridge15 : (q11EdgeS001G013082F03LogP4 * (q11EdgeS001G013082F03LogY ^ 2)) = N3.frac (79274358385609346012379348570228426317019822264016785532606193661959879412093948643745622847182231100801162249) (4084083737313523913328781964043466404984813383849536375580158805873186672233419486590432137384885143942633389515078453435401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4084083737313523913328781964043466404984813383849536375580158805873186672233419486590432137384885143942633389515078453435401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4084083737313523913328781964043466404984813383849536375580158805873186672233419486590432137384885143942633389515078453435401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79274358385609346012379348570228426317019822264016785532606193661959879412093948643745622847182231100801162249 : Int) * 4084083737313523913328781964043466404984813383849536375580158805873186672233419486590432137384885143942633389515078453435401 = (79274358385609346012379348570228426317019822264016785532606193661959879412093948643745622847182231100801162249 : Int) * 4084083737313523913328781964043466404984813383849536375580158805873186672233419486590432137384885143942633389515078453435401 := rfl
  have hBridge19 : (q11EdgeS001G013082F03LogP4 * (q11EdgeS001G013082F03LogY ^ 2)) = q11EdgeS001G013082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F03LogY ^ 2) 4 q11EdgeS001G013082F03LogP4 q11EdgeS001G013082F03LogP5 q11EdgeS001G013082F03LogP4_exact hBridge19
theorem q11EdgeS001G013082F03LogP6_exact : (q11EdgeS001G013082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G013082F03LogP6 := by
  have hBridge1 : q11EdgeS001G013082F03LogP6 = N3.frac (756761941708822673486302423620219989299652731062675008309618334775419709704174597365273483135525180585694838869598289414309168362801) (21543366290349087884625154806852636197690933743045378398757934706513491310096924108827954165826471697611944275611080396871638503144152493783013733681) := rfl
  have hBridge2 : q11EdgeS001G013082F03LogP5 = N3.frac (79274358385609346012379348570228426317019822264016785532606193661959879412093948643745622847182231100801162249) (4084083737313523913328781964043466404984813383849536375580158805873186672233419486590432137384885143942633389515078453435401) := rfl
  have hBridge3 : q11EdgeS001G013082F03LogY = N3.frac (97704209107) (2296727464659) := rfl
  have hInt4 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97704209107 : Int) * (97704209107 : Int) * (5274957046918958093986281 : Int) = (9546112477224381737449 : Int) * 2296727464659 * 2296727464659 := rfl
  have hBridge8 : (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) = N3.frac (9546112477224381737449) (5274957046918958093986281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F03LogY ^ 2) = (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) := pow_two q11EdgeS001G013082F03LogY
  have hBridge10 : (q11EdgeS001G013082F03LogY ^ 2) = N3.frac (9546112477224381737449) (5274957046918958093986281) := hBridge9.trans hBridge8
  have hInt11 : (4084083737313523913328781964043466404984813383849536375580158805873186672233419486590432137384885143942633389515078453435401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21543366290349087884625154806852636197690933743045378398757934706513491310096924108827954165826471697611944275611080396871638503144152493783013733681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79274358385609346012379348570228426317019822264016785532606193661959879412093948643745622847182231100801162249 : Int) * (9546112477224381737449 : Int) * (21543366290349087884625154806852636197690933743045378398757934706513491310096924108827954165826471697611944275611080396871638503144152493783013733681 : Int) = (756761941708822673486302423620219989299652731062675008309618334775419709704174597365273483135525180585694838869598289414309168362801 : Int) * 4084083737313523913328781964043466404984813383849536375580158805873186672233419486590432137384885143942633389515078453435401 * 5274957046918958093986281 := rfl
  have hBridge15 : (q11EdgeS001G013082F03LogP5 * (q11EdgeS001G013082F03LogY ^ 2)) = N3.frac (756761941708822673486302423620219989299652731062675008309618334775419709704174597365273483135525180585694838869598289414309168362801) (21543366290349087884625154806852636197690933743045378398757934706513491310096924108827954165826471697611944275611080396871638503144152493783013733681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21543366290349087884625154806852636197690933743045378398757934706513491310096924108827954165826471697611944275611080396871638503144152493783013733681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21543366290349087884625154806852636197690933743045378398757934706513491310096924108827954165826471697611944275611080396871638503144152493783013733681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (756761941708822673486302423620219989299652731062675008309618334775419709704174597365273483135525180585694838869598289414309168362801 : Int) * 21543366290349087884625154806852636197690933743045378398757934706513491310096924108827954165826471697611944275611080396871638503144152493783013733681 = (756761941708822673486302423620219989299652731062675008309618334775419709704174597365273483135525180585694838869598289414309168362801 : Int) * 21543366290349087884625154806852636197690933743045378398757934706513491310096924108827954165826471697611944275611080396871638503144152493783013733681 := rfl
  have hBridge19 : (q11EdgeS001G013082F03LogP5 * (q11EdgeS001G013082F03LogY ^ 2)) = q11EdgeS001G013082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F03LogY ^ 2) 5 q11EdgeS001G013082F03LogP5 q11EdgeS001G013082F03LogP6 q11EdgeS001G013082F03LogP5_exact hBridge19
def q11EdgeS001G013082F03LogPositive : QI := ⟨((3904221228101 : Rat) / 1099511627776), ((3904221228103 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G013082F03LogPositive_exact : logPos q11EdgeS001G013082F03LogArgument q11EdgeS001G013082F03LogK = q11EdgeS001G013082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G013082F03LogArgument q11EdgeS001G013082F03LogK q11EdgeS001G013082F03LogDown q11EdgeS001G013082F03LogUp q11EdgeS001G013082F03LogY q11EdgeS001G013082F03LogH0 q11EdgeS001G013082F03LogP6 q11EdgeS001G013082F03LogPositive
    q11EdgeS001G013082F03LogDown_exact q11EdgeS001G013082F03LogUp_exact q11EdgeS001G013082F03LogY_exact q11EdgeS001G013082F03LogH0_exact q11EdgeS001G013082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F03LogDown = N3.frac (1197215836883) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G013082F03LogUp = N3.frac (299303959221) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G013082F03LogY = N3.frac (97704209107) (2296727464659) := rfl
  have hBridge7 : q11EdgeS001G013082F03LogH0 = N3.frac (524440593238453974463393314806240614448222754852149458719167124039118484919774156706834827655408520483472660289692902347449124) (524124079621902235543860352052244855306384384260690501532787046753725622936622167445772124297726926805971284987768401524209795) := rfl
  have hBridge8 : q11EdgeS001G013082F03LogP6 = N3.frac (756761941708822673486302423620219989299652731062675008309618334775419709704174597365273483135525180585694838869598289414309168362801) (21543366290349087884625154806852636197690933743045378398757934706513491310096924108827954165826471697611944275611080396871638503144152493783013733681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1197215836883 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197215836882 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G013082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2296727464659 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2296727464658 rfl
  have hInt15 : (0 : Int) * 2296727464659 ≤ (97704209107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97704209107 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G013082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (524124079621902235543860352052244855306384384260690501532787046753725622936622167445772124297726926805971284987768401524209795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1203770168556743368767414620362503494037308509519164519702081147252840346329753648879145576906974975479794094191913668658971473678764134905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (97704209107 : Int) * (524440593238453974463393314806240614448222754852149458719167124039118484919774156706834827655408520483472660289692902347449124 : Int) * (1203770168556743368767414620362503494037308509519164519702081147252840346329753648879145576906974975479794094191913668658971473678764134905 : Int) = (51240053385969037434366618546614812182605321464590009583114369075997838898550640326099176497354340624826705538461730527768900379339972268 : Int) * 2296727464659 * 524124079621902235543860352052244855306384384260690501532787046753725622936622167445772124297726926805971284987768401524209795 := rfl
  have hBridge21 : (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogH0) = N3.frac (51240053385969037434366618546614812182605321464590009583114369075997838898550640326099176497354340624826705538461730527768900379339972268) (1203770168556743368767414620362503494037308509519164519702081147252840346329753648879145576906974975479794094191913668658971473678764134905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1203770168556743368767414620362503494037308509519164519702081147252840346329753648879145576906974975479794094191913668658971473678764134905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1203770168556743368767414620362503494037308509519164519702081147252840346329753648879145576906974975479794094191913668658971473678764134905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (51240053385969037434366618546614812182605321464590009583114369075997838898550640326099176497354340624826705538461730527768900379339972268 : Int) * (1203770168556743368767414620362503494037308509519164519702081147252840346329753648879145576906974975479794094191913668658971473678764134905 : Int) = (102480106771938074868733237093229624365210642929180019166228738151995677797101280652198352994708681249653411076923461055537800758679944536 : Int) * 1 * 1203770168556743368767414620362503494037308509519164519702081147252840346329753648879145576906974975479794094191913668658971473678764134905 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogH0)) = N3.frac (102480106771938074868733237093229624365210642929180019166228738151995677797101280652198352994708681249653411076923461055537800758679944536) (1203770168556743368767414620362503494037308509519164519702081147252840346329753648879145576906974975479794094191913668658971473678764134905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21543366290349087884625154806852636197690933743045378398757934706513491310096924108827954165826471697611944275611080396871638503144152493783013733681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49479241040253626677308305306118041973753188165734964903366596493149794150017336876022760171304489601403700480959825007834813814389435157047533392237340565479779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97704209107 : Int) * (756761941708822673486302423620219989299652731062675008309618334775419709704174597365273483135525180585694838869598289414309168362801 : Int) * (49479241040253626677308305306118041973753188165734964903366596493149794150017336876022760171304489601403700480959825007834813814389435157047533392237340565479779 : Int) = (73938826996938155397088476697630869787874572918231233334665912380258737200625911971814211656515590264208665269805902774025167543666377744228707 : Int) * 2296727464659 * 21543366290349087884625154806852636197690933743045378398757934706513491310096924108827954165826471697611944275611080396871638503144152493783013733681 := rfl
  have hBridge31 : (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogP6) = N3.frac (73938826996938155397088476697630869787874572918231233334665912380258737200625911971814211656515590264208665269805902774025167543666377744228707) (49479241040253626677308305306118041973753188165734964903366596493149794150017336876022760171304489601403700480959825007834813814389435157047533392237340565479779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2296727464659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (97704209107 : Int) * (97704209107 : Int) * (5274957046918958093986281 : Int) = (9546112477224381737449 : Int) * 2296727464659 * 2296727464659 := rfl
  have hBridge36 : (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) = N3.frac (9546112477224381737449) (5274957046918958093986281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G013082F03LogY ^ 2) = (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogY) := pow_two q11EdgeS001G013082F03LogY
  have hBridge38 : (q11EdgeS001G013082F03LogY ^ 2) = N3.frac (9546112477224381737449) (5274957046918958093986281) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5274957046918958093986281 - (9546112477224381737449 : Int) * 1) * (5274957046918958093986281 : Int) = (5265410934441733712248832 : Int) * 1 * 5274957046918958093986281 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G013082F03LogY ^ 2)) = N3.frac (5265410934441733712248832) (5274957046918958093986281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49479241040253626677308305306118041973753188165734964903366596493149794150017336876022760171304489601403700480959825007834813814389435157047533392237340565479779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5274957046918958093986281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49389698244728145963046063749097491677533876354297905727882409803384985510561732392951764075168146585369491998151503496072685485624563683421958580980431074623488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5265410934441733712248832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (73938826996938155397088476697630869787874572918231233334665912380258737200625911971814211656515590264208665269805902774025167543666377744228707 : Int) * 5274957046918958093986281 * (49389698244728145963046063749097491677533876354297905727882409803384985510561732392951764075168146585369491998151503496072685485624563683421958580980431074623488 : Int) = (73938826996938155397088476697630869787874572918231233334665912380258737200625911971814211656515590264208665269805902774025167543666377744228707 : Int) * 49479241040253626677308305306118041973753188165734964903366596493149794150017336876022760171304489601403700480959825007834813814389435157047533392237340565479779 * (5265410934441733712248832 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogP6) / ((1 : Rat) - (q11EdgeS001G013082F03LogY ^ 2))) = N3.frac (73938826996938155397088476697630869787874572918231233334665912380258737200625911971814211656515590264208665269805902774025167543666377744228707) (49389698244728145963046063749097491677533876354297905727882409803384985510561732392951764075168146585369491998151503496072685485624563683421958580980431074623488) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49389698244728145963046063749097491677533876354297905727882409803384985510561732392951764075168146585369491998151503496072685485624563683421958580980431074623488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24694849122364072981523031874548745838766938177148952863941204901692492755280866196475882037584073292684745999075751748036342742812281841710979290490215537311744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (73938826996938155397088476697630869787874572918231233334665912380258737200625911971814211656515590264208665269805902774025167543666377744228707 : Int) * (24694849122364072981523031874548745838766938177148952863941204901692492755280866196475882037584073292684745999075751748036342742812281841710979290490215537311744 : Int) = (73938826996938155397088476697630869787874572918231233334665912380258737200625911971814211656515590264208665269805902774025167543666377744228707 : Int) * 1 * 49389698244728145963046063749097491677533876354297905727882409803384985510561732392951764075168146585369491998151503496072685485624563683421958580980431074623488 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogP6) / ((1 : Rat) - (q11EdgeS001G013082F03LogY ^ 2)))) = N3.frac (73938826996938155397088476697630869787874572918231233334665912380258737200625911971814211656515590264208665269805902774025167543666377744228707) (24694849122364072981523031874548745838766938177148952863941204901692492755280866196475882037584073292684745999075751748036342742812281841710979290490215537311744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G013082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G013082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G013082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G013082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((299303959221 : Int) * 1099511627776 - (1197215836883 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G013082F03LogUp - q11EdgeS001G013082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1197215836883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1197215836883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1197215836883 : Int) = (1 : Int) * 1099511627776 * (1197215836883 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G013082F03LogUp - q11EdgeS001G013082F03LogDown) / q11EdgeS001G013082F03LogDown) = N3.frac (1) (1197215836883) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1203770168556743368767414620362503494037308509519164519702081147252840346329753648879145576906974975479794094191913668658971473678764134905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24694849122364072981523031874548745838766938177148952863941204901692492755280866196475882037584073292684745999075751748036342742812281841710979290490215537311744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (864319719282742554353306115609206104356842836200213350237942171559237246434830316876655871315442565243966109967651311181271995998429864459884275167157543805911040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((102480106771938074868733237093229624365210642929180019166228738151995677797101280652198352994708681249653411076923461055537800758679944536 : Int) * 24694849122364072981523031874548745838766938177148952863941204901692492755280866196475882037584073292684745999075751748036342742812281841710979290490215537311744 - (73938826996938155397088476697630869787874572918231233334665912380258737200625911971814211656515590264208665269805902774025167543666377744228707 : Int) * 1203770168556743368767414620362503494037308509519164519702081147252840346329753648879145576906974975479794094191913668658971473678764134905) * (864319719282742554353306115609206104356842836200213350237942171559237246434830316876655871315442565243966109967651311181271995998429864459884275167157543805911040 : Int) = (73581801103598056745881528901811831389630311408019591346014634102055571995928459916116213301073317308211590716623848591442669139808409033644724169252948805283703 : Int) * 1203770168556743368767414620362503494037308509519164519702081147252840346329753648879145576906974975479794094191913668658971473678764134905 * 24694849122364072981523031874548745838766938177148952863941204901692492755280866196475882037584073292684745999075751748036342742812281841710979290490215537311744 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogP6) / ((1 : Rat) - (q11EdgeS001G013082F03LogY ^ 2))))) = N3.frac (73581801103598056745881528901811831389630311408019591346014634102055571995928459916116213301073317308211590716623848591442669139808409033644724169252948805283703) (864319719282742554353306115609206104356842836200213350237942171559237246434830316876655871315442565243966109967651311181271995998429864459884275167157543805911040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G013082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (864319719282742554353306115609206104356842836200213350237942171559237246434830316876655871315442565243966109967651311181271995998429864459884275167157543805911040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (16485590348868228041711923896965143286835533832554118160971492224869484833428007447751157213505603127364465903618837569833221359222981728742299559920454860800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((73581801103598056745881528901811831389630311408019591346014634102055571995928459916116213301073317308211590716623848591442669139808409033644724169252948805283703 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 864319719282742554353306115609206104356842836200213350237942171559237246434830316876655871315442565243966109967651311181271995998429864459884275167157543805911040) * (16485590348868228041711923896965143286835533832554118160971492224869484833428007447751157213505603127364465903618837569833221359222981728742299559920454860800000000000000000000 : Int) = (58538163828269577809730246009574174193703906388740660770640676975266583875994050712990361175761012735406747940902422029970936581364414821611208876941026869615292126622561367643 : Int) * 864319719282742554353306115609206104356842836200213350237942171559237246434830316876655871315442565243966109967651311181271995998429864459884275167157543805911040 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogP6) / ((1 : Rat) - (q11EdgeS001G013082F03LogY ^ 2))))) + ((q11EdgeS001G013082F03LogK : Rat) * L2.lo)) = N3.frac (58538163828269577809730246009574174193703906388740660770640676975266583875994050712990361175761012735406747940902422029970936581364414821611208876941026869615292126622561367643) (16485590348868228041711923896965143286835533832554118160971492224869484833428007447751157213505603127364465903618837569833221359222981728742299559920454860800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1203770168556743368767414620362503494037308509519164519702081147252840346329753648879145576906974975479794094191913668658971473678764134905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24694849122364072981523031874548745838766938177148952863941204901692492755280866196475882037584073292684745999075751748036342742812281841710979290490215537311744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (864319719282742554353306115609206104356842836200213350237942171559237246434830316876655871315442565243966109967651311181271995998429864459884275167157543805911040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((102480106771938074868733237093229624365210642929180019166228738151995677797101280652198352994708681249653411076923461055537800758679944536 : Int) * 24694849122364072981523031874548745838766938177148952863941204901692492755280866196475882037584073292684745999075751748036342742812281841710979290490215537311744 + (73938826996938155397088476697630869787874572918231233334665912380258737200625911971814211656515590264208665269805902774025167543666377744228707 : Int) * 1203770168556743368767414620362503494037308509519164519702081147252840346329753648879145576906974975479794094191913668658971473678764134905) * (864319719282742554353306115609206104356842836200213350237942171559237246434830316876655871315442565243966109967651311181271995998429864459884275167157543805911040 : Int) = (73581801103598061921599418687482709185823680242180476497234738378241905422542326534227817344887155335206406672715167086049238026221603215406452225899390901293193 : Int) * 1203770168556743368767414620362503494037308509519164519702081147252840346329753648879145576906974975479794094191913668658971473678764134905 * 24694849122364072981523031874548745838766938177148952863941204901692492755280866196475882037584073292684745999075751748036342742812281841710979290490215537311744 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogP6) / ((1 : Rat) - (q11EdgeS001G013082F03LogY ^ 2))))) = N3.frac (73581801103598061921599418687482709185823680242180476497234738378241905422542326534227817344887155335206406672715167086049238026221603215406452225899390901293193) (864319719282742554353306115609206104356842836200213350237942171559237246434830316876655871315442565243966109967651311181271995998429864459884275167157543805911040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (864319719282742554353306115609206104356842836200213350237942171559237246434830316876655871315442565243966109967651311181271995998429864459884275167157543805911040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1197215836883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (864319719282742554353306115609206104356842836200213350237942171559237246434830316876655871315442565243966109967651311181271995998429864459884275167157543805911040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((73581801103598061921599418687482709185823680242180476497234738378241905422542326534227817344887155335206406672715167086049238026221603215406452225899390901293193 : Int) * 1197215836883 + (1 : Int) * 864319719282742554353306115609206104356842836200213350237942171559237246434830316876655871315442565243966109967651311181271995998429864459884275167157543805911040) * (864319719282742554353306115609206104356842836200213350237942171559237246434830316876655871315442565243966109967651311181271995998429864459884275167157543805911040 : Int) = (73581801104320003356598335847854502215631976946865993909621272726673822039700951283227349174927256195841893209415832226650472098129070291797627222023044542632073 : Int) * 864319719282742554353306115609206104356842836200213350237942171559237246434830316876655871315442565243966109967651311181271995998429864459884275167157543805911040 * 1197215836883 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogP6) / ((1 : Rat) - (q11EdgeS001G013082F03LogY ^ 2))))) + ((q11EdgeS001G013082F03LogUp - q11EdgeS001G013082F03LogDown) / q11EdgeS001G013082F03LogDown)) = N3.frac (73581801104320003356598335847854502215631976946865993909621272726673822039700951283227349174927256195841893209415832226650472098129070291797627222023044542632073) (864319719282742554353306115609206104356842836200213350237942171559237246434830316876655871315442565243966109967651311181271995998429864459884275167157543805911040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G013082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (864319719282742554353306115609206104356842836200213350237942171559237246434830316876655871315442565243966109967651311181271995998429864459884275167157543805911040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (16485590348868228041711923896965143286835533832554118160971492224869484833428007447751157213505603127364465903618837569833221359222981728742299559920454860800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((73581801104320003356598335847854502215631976946865993909621272726673822039700951283227349174927256195841893209415832226650472098129070291797627222023044542632073 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 864319719282742554353306115609206104356842836200213350237942171559237246434830316876655871315442565243966109967651311181271995998429864459884275167157543805911040) * (16485590348868228041711923896965143286835533832554118160971492224869484833428007447751157213505603127364465903618837569833221359222981728742299559920454860800000000000000000000 : Int) = (58538163828283347848621817160210015250485068576639152307456145816926498213056165471003272440295545100671899572245676051833493678001357071177463741304930774714165100557417548197 : Int) * 864319719282742554353306115609206104356842836200213350237942171559237246434830316876655871315442565243966109967651311181271995998429864459884275167157543805911040 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogP6) / ((1 : Rat) - (q11EdgeS001G013082F03LogY ^ 2))))) + ((q11EdgeS001G013082F03LogUp - q11EdgeS001G013082F03LogDown) / q11EdgeS001G013082F03LogDown)) + ((q11EdgeS001G013082F03LogK : Rat) * L2.hi)) = N3.frac (58538163828283347848621817160210015250485068576639152307456145816926498213056165471003272440295545100671899572245676051833493678001357071177463741304930774714165100557417548197) (16485590348868228041711923896965143286835533832554118160971492224869484833428007447751157213505603127364465903618837569833221359222981728742299559920454860800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (16485590348868228041711923896965143286835533832554118160971492224869484833428007447751157213505603127364465903618837569833221359222981728742299559920454860800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3904221228101 : Int) * 16485590348868228041711923896965143286835533832554118160971492224869484833428007447751157213505603127364465903618837569833221359222981728742299559920454860800000000000000000000 ≤ (58538163828269577809730246009574174193703906388740660770640676975266583875994050712990361175761012735406747940902422029970936581364414821611208876941026869615292126622561367643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10540902484537829983127238211890838313795262671770350043452798227565374103527798202373442901738428301479579461968893692718199458096097313099210464552557703729154503607706451968 rfl
  have hInt114 : (58538163828269577809730246009574174193703906388740660770640676975266583875994050712990361175761012735406747940902422029970936581364414821611208876941026869615292126622561367643 : Int) * 1099511627776 < ((3904221228101 : Int)+1) * 16485590348868228041711923896965143286835533832554118160971492224869484833428007447751157213505603127364465903618837569833221359222981728742299559920454860800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5944687864330398058584685685074304973040271160783768117518693997304110729900209245377714311767174825884886441649943877115021901126884415643089095367897157070845496392293548031 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogP6) / ((1 : Rat) - (q11EdgeS001G013082F03LogY ^ 2))))) + ((q11EdgeS001G013082F03LogK : Rat) * L2.lo))) = N3.frac (3904221228101) 1099511627776 := root129_rdn_cert (3904221228101 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (16485590348868228041711923896965143286835533832554118160971492224869484833428007447751157213505603127364465903618837569833221359222981728742299559920454860800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3904221228103 : Int)-1) * 16485590348868228041711923896965143286835533832554118160971492224869484833428007447751157213505603127364465903618837569833221359222981728742299559920454860800000000000000000000 < (58538163828283347848621817160210015250485068576639152307456145816926498213056165471003272440295545100671899572245676051833493678001357071177463741304930774714165100557417548197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9195630011879824543150212063193375256291727138152209312582920554581612473788194447632505583875097199798204533108900791909886214773231461190988417936952637096893368990403919871 rfl
  have hInt118 : (58538163828283347848621817160210015250485068576639152307456145816926498213056165471003272440295545100671899572245676051833493678001357071177463741304930774714165100557417548197 : Int) * 1099511627776 ≤ (3904221228103 : Int) * 16485590348868228041711923896965143286835533832554118160971492224869484833428007447751157213505603127364465903618837569833221359222981728742299559920454860800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7289960336988403498561711833771768030543806694401908848388571670287872359639813000118651629630505927566261370509936777923335144449750267551311141983502223703106631009596080128 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogP6) / ((1 : Rat) - (q11EdgeS001G013082F03LogY ^ 2))))) + ((q11EdgeS001G013082F03LogUp - q11EdgeS001G013082F03LogDown) / q11EdgeS001G013082F03LogDown)) + ((q11EdgeS001G013082F03LogK : Rat) * L2.hi))) = N3.frac (3904221228103) 1099511627776 := root129_rup_cert (3904221228103 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G013082F03LogPositive.lo = N3.frac (3904221228101) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G013082F03LogPositive.hi = N3.frac (3904221228103) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3904221228101 : Int) * 1099511627776 = (3904221228101 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogP6) / ((1 : Rat) - (q11EdgeS001G013082F03LogY ^ 2))))) + ((q11EdgeS001G013082F03LogK : Rat) * L2.lo))) = q11EdgeS001G013082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3904221228103 : Int) * 1099511627776 = (3904221228103 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G013082F03LogY * q11EdgeS001G013082F03LogP6) / ((1 : Rat) - (q11EdgeS001G013082F03LogY ^ 2))))) + ((q11EdgeS001G013082F03LogUp - q11EdgeS001G013082F03LogDown) / q11EdgeS001G013082F03LogDown)) + ((q11EdgeS001G013082F03LogK : Rat) * L2.hi))) = q11EdgeS001G013082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G013082F03LogValue : QI := ⟨((3904221228101 : Rat) / 1099511627776), ((3904221228103 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G013082F03LogValue_exact : logI q11EdgeS001G013082F03LogArgument = q11EdgeS001G013082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G013082F03LogArgument q11EdgeS001G013082F03LogK q11EdgeS001G013082F03LogPositive q11EdgeS001G013082F03LogValue q11EdgeS001G013082F03LogK_exact q11EdgeS001G013082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F03LogArgument = N3.frac (213385839501412228657230236990685064763881) (6124110115173001632499805317872025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6124110115173001632499805317872025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6124110115173001632499805317872024999999 rfl
  have hInt7 : (0 : Int) * 6124110115173001632499805317872025000000 < (213385839501412228657230236990685064763881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213385839501412228657230236990685064763880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G013082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082F03LogPositive.lo = N3.frac (3904221228101) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G013082F03LogPositive.hi = N3.frac (3904221228103) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G013082F03LogValue.lo = N3.frac (3904221228101) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G013082F03LogValue.hi = N3.frac (3904221228103) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3904221228101 : Int) * 1099511627776 = (3904221228101 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G013082F03LogPositive.lo = q11EdgeS001G013082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3904221228103 : Int) * 1099511627776 = (3904221228103 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G013082F03LogPositive.hi = q11EdgeS001G013082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G013082F03AtanMagnitude : Rat := ((461878647691468664109 : Rat) / 7345359631250000000)
def q11EdgeS001G013082F03AtanReduced : Rat := ((7345359631250000000 : Rat) / 461878647691468664109)
def q11EdgeS001G013082F03AtanRatio : Rat := ((7345359631250000000 : Rat) / 461878647691468664109)
def q11EdgeS001G013082F03AtanDown : Rat := ((17485779793 : Rat) / 1099511627776)
def q11EdgeS001G013082F03AtanUp : Rat := ((8742889897 : Rat) / 549755813888)
def q11EdgeS001G013082F03AtanIndex : Nat := 0
theorem q11EdgeS001G013082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G013082F03AtanArgument = q11EdgeS001G013082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G013082F03AtanArgument = N3.frac (461878647691468664109) (7345359631250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt5 : (0 : Int) * 7345359631250000000 ≤ (461878647691468664109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 461878647691468664109 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G013082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G013082F03AtanMagnitude = N3.frac (461878647691468664109) (7345359631250000000) := rfl
  have hInt8 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (461878647691468664109 : Int) * 7345359631250000000 = (461878647691468664109 : Int) * 7345359631250000000 := rfl
  have hBridge11 : q11EdgeS001G013082F03AtanArgument = q11EdgeS001G013082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G013082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G013082F03AtanMagnitude = q11EdgeS001G013082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G013082F03AtanMagnitude = N3.frac (461878647691468664109) (7345359631250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt5 : (1 : Int) * 7345359631250000000 < (461878647691468664109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454533288060218664108 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G013082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (461878647691468664109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (461878647691468664109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7345359631250000000 * (461878647691468664109 : Int) = (7345359631250000000 : Int) * 1 * (461878647691468664109 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G013082F03AtanMagnitude) = N3.frac (7345359631250000000) (461878647691468664109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G013082F03AtanReduced = N3.frac (7345359631250000000) (461878647691468664109) := rfl
  have hInt14 : (461878647691468664109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (461878647691468664109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7345359631250000000 : Int) * 461878647691468664109 = (7345359631250000000 : Int) * 461878647691468664109 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G013082F03AtanMagnitude) = q11EdgeS001G013082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G013082F03AtanIndex_exact : atIdx q11EdgeS001G013082F03AtanReduced = q11EdgeS001G013082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G013082F03AtanReduced = N3.frac (7345359631250000000) (461878647691468664109) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (461878647691468664109 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461878647691468664108 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7345359631250000000 : Int) * 8 < (1 : Int) * 461878647691468664109 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 403115770641468664108 rfl
  have hBridge13 : q11EdgeS001G013082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G013082F03AtanIndex]
theorem q11EdgeS001G013082F03AtanRatio_exact : (q11EdgeS001G013082F03AtanReduced - (q11EdgeS001G013082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G013082F03AtanReduced * ((q11EdgeS001G013082F03AtanIndex : Rat) / 4)) = q11EdgeS001G013082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G013082F03AtanReduced = N3.frac (7345359631250000000) (461878647691468664109) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G013082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G013082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G013082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G013082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (461878647691468664109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (461878647691468664109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7345359631250000000 : Int) * 1 - (0 : Int) * 461878647691468664109) * (461878647691468664109 : Int) = (7345359631250000000 : Int) * 461878647691468664109 * 1 := rfl
  have hBridge16 : (q11EdgeS001G013082F03AtanReduced - ((q11EdgeS001G013082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (7345359631250000000) (461878647691468664109) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (461878647691468664109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7345359631250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 461878647691468664109 * 1 := rfl
  have hBridge22 : (q11EdgeS001G013082F03AtanReduced * ((q11EdgeS001G013082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G013082F03AtanReduced * ((q11EdgeS001G013082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (461878647691468664109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (461878647691468664109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7345359631250000000 : Int) * 1 * (461878647691468664109 : Int) = (7345359631250000000 : Int) * 461878647691468664109 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082F03AtanReduced - ((q11EdgeS001G013082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082F03AtanReduced * ((q11EdgeS001G013082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7345359631250000000) (461878647691468664109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G013082F03AtanRatio = N3.frac (7345359631250000000) (461878647691468664109) := rfl
  have hInt35 : (461878647691468664109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (461878647691468664109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7345359631250000000 : Int) * 461878647691468664109 = (7345359631250000000 : Int) * 461878647691468664109 := rfl
  have hBridge38 : ((q11EdgeS001G013082F03AtanReduced - ((q11EdgeS001G013082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082F03AtanReduced * ((q11EdgeS001G013082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G013082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G013082F03AtanDown_exact : rdn q11EdgeS001G013082F03AtanRatio = q11EdgeS001G013082F03AtanDown := by
  have hBridge1 : q11EdgeS001G013082F03AtanRatio = N3.frac (7345359631250000000) (461878647691468664109) := rfl
  have hInt2 : 0 < (461878647691468664109 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (17485779793 : Int) * 461878647691468664109 ≤ (7345359631250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134157752230143450563 rfl
  have hInt4 : (7345359631250000000 : Int) * 1099511627776 < ((17485779793 : Int)+1) * 461878647691468664109 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327720895461325213545 rfl
  have hBridge5 : (rdn q11EdgeS001G013082F03AtanRatio) = N3.frac (17485779793) 1099511627776 := root129_rdn_cert (17485779793 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082F03AtanDown = N3.frac (17485779793) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17485779793 : Int) * 1099511627776 = (17485779793 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G013082F03AtanRatio) = q11EdgeS001G013082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G013082F03AtanUp_exact : rup q11EdgeS001G013082F03AtanRatio = q11EdgeS001G013082F03AtanUp := by
  have hBridge1 : q11EdgeS001G013082F03AtanRatio = N3.frac (7345359631250000000) (461878647691468664109) := rfl
  have hInt2 : 0 < (461878647691468664109 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((17485779794 : Int)-1) * 461878647691468664109 < (7345359631250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134157752230143450562 rfl
  have hInt4 : (7345359631250000000 : Int) * 1099511627776 ≤ (17485779794 : Int) * 461878647691468664109 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 327720895461325213546 rfl
  have hBridge5 : (rup q11EdgeS001G013082F03AtanRatio) = N3.frac (17485779794) 1099511627776 := root129_rup_cert (17485779794 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082F03AtanUp = N3.frac (8742889897) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17485779794 : Int) * 549755813888 = (8742889897 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G013082F03AtanRatio) = q11EdgeS001G013082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G013082F03AtanH0 : Rat := ((8946741630728232036433526263285053308266347083715746938957575294623110833495547010539416109844753727442120135684620521829733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G013082F03AtanH1 : Rat := ((2466690723102638601139887353343089268765225504959316171905655942640411818507374479658472685579104443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G013082F03AtanH2 : Rat := ((1224203864796402885510349206448192267457938581250959819257659222312028626213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G013082F03AtanH3 : Rat := ((144660206314698787070810236962832646868260339805439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G013082F03AtanH4 : Rat := ((13295432243306197337662295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G013082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082F03AtanP1 : Rat := ((305752494969287122849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G013082F03AtanP2 : Rat := ((93484588179943947365849797332892417876801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G013082F03AtanP3 : Rat := ((28583146077194190194974808192262847454211136086745454634126049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G013082F03AtanP4 : Rat := ((8739368227173715597560131340701615283380695892744319464044995598656698004813993601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G013082F03AtanP5 : Rat := ((2672083639913679199635887082863137054221386167697092708290073640600991952075521687974625502926786889249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G013082F03AtanP6 : Rat := ((816996239670221623348409817620834893948255817439097040480585706417915677825489592892018067133494066644548429578338020350401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G013082F03AtanH6_exact : hsum (-q11EdgeS001G013082F03AtanDown ^ 2) 6 0 = q11EdgeS001G013082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G013082F03AtanDown = N3.frac (17485779793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17485779793 : Int) * (17485779793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305752494969287122849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanDown) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F03AtanDown ^ 2) = (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanDown) := pow_two q11EdgeS001G013082F03AtanDown
  have hBridge8 : (q11EdgeS001G013082F03AtanDown ^ 2) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F03AtanDown ^ 2)) = N3.frac (-305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G013082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G013082F03AtanH5_exact : hsum (-q11EdgeS001G013082F03AtanDown ^ 2) 5 1 = q11EdgeS001G013082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G013082F03AtanDown = N3.frac (17485779793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17485779793 : Int) * (17485779793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305752494969287122849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanDown) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F03AtanDown ^ 2) = (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanDown) := pow_two q11EdgeS001G013082F03AtanDown
  have hBridge8 : (q11EdgeS001G013082F03AtanDown ^ 2) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F03AtanDown ^ 2)) = N3.frac (-305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-305752494969287122849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F03AtanDown ^ 2)) * q11EdgeS001G013082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082F03AtanDown ^ 2)) * q11EdgeS001G013082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082F03AtanDown ^ 2)) * q11EdgeS001G013082F03AtanH6)) = q11EdgeS001G013082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F03AtanDown ^ 2) 5 0 q11EdgeS001G013082F03AtanH6 q11EdgeS001G013082F03AtanH5 q11EdgeS001G013082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_58f36df4967dfef8 : q11EdgeS001G013082F03AtanH4 = N3.frac (13295432243306197337662295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G013082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F03AtanH4_exact : hsum (-q11EdgeS001G013082F03AtanDown ^ 2) 4 2 = q11EdgeS001G013082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G013082F03AtanDown = N3.frac (17485779793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17485779793 : Int) * (17485779793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305752494969287122849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanDown) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F03AtanDown ^ 2) = (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanDown) := pow_two q11EdgeS001G013082F03AtanDown
  have hBridge8 : (q11EdgeS001G013082F03AtanDown ^ 2) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F03AtanDown ^ 2)) = N3.frac (-305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F03AtanH4 = N3.frac (13295432243306197337662295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_58f36df4967dfef8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-305752494969287122849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-305752494969287122849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F03AtanDown ^ 2)) * q11EdgeS001G013082F03AtanH5) = N3.frac (-305752494969287122849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-305752494969287122849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295432243306197337662295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082F03AtanDown ^ 2)) * q11EdgeS001G013082F03AtanH5)) = N3.frac (13295432243306197337662295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295432243306197337662295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295432243306197337662295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082F03AtanDown ^ 2)) * q11EdgeS001G013082F03AtanH5)) = q11EdgeS001G013082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F03AtanDown ^ 2) 4 1 q11EdgeS001G013082F03AtanH5 q11EdgeS001G013082F03AtanH4 q11EdgeS001G013082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_38dda3dbba59d651 : q11EdgeS001G013082F03AtanH3 = N3.frac (144660206314698787070810236962832646868260339805439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G013082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F03AtanH3_exact : hsum (-q11EdgeS001G013082F03AtanDown ^ 2) 3 3 = q11EdgeS001G013082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G013082F03AtanDown = N3.frac (17485779793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17485779793 : Int) * (17485779793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305752494969287122849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanDown) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F03AtanDown ^ 2) = (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanDown) := pow_two q11EdgeS001G013082F03AtanDown
  have hBridge8 : (q11EdgeS001G013082F03AtanDown ^ 2) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F03AtanDown ^ 2)) = N3.frac (-305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F03AtanH3 = N3.frac (144660206314698787070810236962832646868260339805439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_38dda3dbba59d651
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F03AtanH4 = N3.frac (13295432243306197337662295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_58f36df4967dfef8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-305752494969287122849 : Int) * (13295432243306197337662295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-4065111580085975907794496582767439668140278455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F03AtanDown ^ 2)) * q11EdgeS001G013082F03AtanH4) = N3.frac (-4065111580085975907794496582767439668140278455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-4065111580085975907794496582767439668140278455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144660206314698787070810236962832646868260339805439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082F03AtanDown ^ 2)) * q11EdgeS001G013082F03AtanH4)) = N3.frac (144660206314698787070810236962832646868260339805439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144660206314698787070810236962832646868260339805439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144660206314698787070810236962832646868260339805439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082F03AtanDown ^ 2)) * q11EdgeS001G013082F03AtanH4)) = q11EdgeS001G013082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F03AtanDown ^ 2) 3 2 q11EdgeS001G013082F03AtanH4 q11EdgeS001G013082F03AtanH3 q11EdgeS001G013082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_107c8b0e9ef87993 : q11EdgeS001G013082F03AtanH2 = N3.frac (1224203864796402885510349206448192267457938581250959819257659222312028626213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G013082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F03AtanH2_exact : hsum (-q11EdgeS001G013082F03AtanDown ^ 2) 2 4 = q11EdgeS001G013082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G013082F03AtanDown = N3.frac (17485779793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17485779793 : Int) * (17485779793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305752494969287122849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanDown) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F03AtanDown ^ 2) = (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanDown) := pow_two q11EdgeS001G013082F03AtanDown
  have hBridge8 : (q11EdgeS001G013082F03AtanDown ^ 2) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F03AtanDown ^ 2)) = N3.frac (-305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F03AtanH2 = N3.frac (1224203864796402885510349206448192267457938581250959819257659222312028626213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_107c8b0e9ef87993
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F03AtanH3 = N3.frac (144660206314698787070810236962832646868260339805439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_38dda3dbba59d651
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-305752494969287122849 : Int) * (144660206314698787070810236962832646868260339805439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-44230219003490978175192313330052802101551856768823744122775036751375711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F03AtanDown ^ 2)) * q11EdgeS001G013082F03AtanH3) = N3.frac (-44230219003490978175192313330052802101551856768823744122775036751375711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-44230219003490978175192313330052802101551856768823744122775036751375711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224203864796402885510349206448192267457938581250959819257659222312028626213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082F03AtanDown ^ 2)) * q11EdgeS001G013082F03AtanH3)) = N3.frac (1224203864796402885510349206448192267457938581250959819257659222312028626213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224203864796402885510349206448192267457938581250959819257659222312028626213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224203864796402885510349206448192267457938581250959819257659222312028626213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082F03AtanDown ^ 2)) * q11EdgeS001G013082F03AtanH3)) = q11EdgeS001G013082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F03AtanDown ^ 2) 2 3 q11EdgeS001G013082F03AtanH3 q11EdgeS001G013082F03AtanH2 q11EdgeS001G013082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_990cd8d5830243ae : q11EdgeS001G013082F03AtanH1 = N3.frac (2466690723102638601139887353343089268765225504959316171905655942640411818507374479658472685579104443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G013082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F03AtanH1_exact : hsum (-q11EdgeS001G013082F03AtanDown ^ 2) 1 5 = q11EdgeS001G013082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G013082F03AtanDown = N3.frac (17485779793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17485779793 : Int) * (17485779793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305752494969287122849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanDown) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F03AtanDown ^ 2) = (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanDown) := pow_two q11EdgeS001G013082F03AtanDown
  have hBridge8 : (q11EdgeS001G013082F03AtanDown ^ 2) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F03AtanDown ^ 2)) = N3.frac (-305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F03AtanH1 = N3.frac (2466690723102638601139887353343089268765225504959316171905655942640411818507374479658472685579104443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_990cd8d5830243ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F03AtanH2 = N3.frac (1224203864796402885510349206448192267457938581250959819257659222312028626213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_107c8b0e9ef87993
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-305752494969287122849 : Int) * (1224203864796402885510349206448192267457938581250959819257659222312028626213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-374303386012544026362717282743423600898218362617777383177114394251964769265355618048524832640837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F03AtanDown ^ 2)) * q11EdgeS001G013082F03AtanH2) = N3.frac (-374303386012544026362717282743423600898218362617777383177114394251964769265355618048524832640837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-374303386012544026362717282743423600898218362617777383177114394251964769265355618048524832640837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466690723102638601139887353343089268765225504959316171905655942640411818507374479658472685579104443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082F03AtanDown ^ 2)) * q11EdgeS001G013082F03AtanH2)) = N3.frac (2466690723102638601139887353343089268765225504959316171905655942640411818507374479658472685579104443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466690723102638601139887353343089268765225504959316171905655942640411818507374479658472685579104443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466690723102638601139887353343089268765225504959316171905655942640411818507374479658472685579104443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082F03AtanDown ^ 2)) * q11EdgeS001G013082F03AtanH2)) = q11EdgeS001G013082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F03AtanDown ^ 2) 1 4 q11EdgeS001G013082F03AtanH2 q11EdgeS001G013082F03AtanH1 q11EdgeS001G013082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ff1510c1901c2b52 : q11EdgeS001G013082F03AtanH0 = N3.frac (8946741630728232036433526263285053308266347083715746938957575294623110833495547010539416109844753727442120135684620521829733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G013082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F03AtanH0_exact : hsum (-q11EdgeS001G013082F03AtanDown ^ 2) 0 6 = q11EdgeS001G013082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G013082F03AtanDown = N3.frac (17485779793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17485779793 : Int) * (17485779793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305752494969287122849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanDown) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082F03AtanDown ^ 2) = (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanDown) := pow_two q11EdgeS001G013082F03AtanDown
  have hBridge8 : (q11EdgeS001G013082F03AtanDown ^ 2) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082F03AtanDown ^ 2)) = N3.frac (-305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082F03AtanH0 = N3.frac (8946741630728232036433526263285053308266347083715746938957575294623110833495547010539416109844753727442120135684620521829733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff1510c1901c2b52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082F03AtanH1 = N3.frac (2466690723102638601139887353343089268765225504959316171905655942640411818507374479658472685579104443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_990cd8d5830243ae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-305752494969287122849 : Int) * (2466690723102638601139887353343089268765225504959316171905655942640411818507374479658472685579104443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-754196842906226724233667705382836286083488437512533000659375790233176792807728852305039270923858483284355200949542718107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082F03AtanDown ^ 2)) * q11EdgeS001G013082F03AtanH1) = N3.frac (-754196842906226724233667705382836286083488437512533000659375790233176792807728852305039270923858483284355200949542718107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-754196842906226724233667705382836286083488437512533000659375790233176792807728852305039270923858483284355200949542718107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946741630728232036433526263285053308266347083715746938957575294623110833495547010539416109844753727442120135684620521829733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082F03AtanDown ^ 2)) * q11EdgeS001G013082F03AtanH1)) = N3.frac (8946741630728232036433526263285053308266347083715746938957575294623110833495547010539416109844753727442120135684620521829733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946741630728232036433526263285053308266347083715746938957575294623110833495547010539416109844753727442120135684620521829733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946741630728232036433526263285053308266347083715746938957575294623110833495547010539416109844753727442120135684620521829733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082F03AtanDown ^ 2)) * q11EdgeS001G013082F03AtanH1)) = q11EdgeS001G013082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082F03AtanDown ^ 2) 0 5 q11EdgeS001G013082F03AtanH1 q11EdgeS001G013082F03AtanH0 q11EdgeS001G013082F03AtanH1_exact hBridge33
theorem q11EdgeS001G013082F03AtanP0_exact : (q11EdgeS001G013082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G013082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G013082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3615a5d4cf594ad5 : q11EdgeS001G013082F03AtanP1 = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G013082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F03AtanP1_exact : (q11EdgeS001G013082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G013082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G013082F03AtanP1 = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3615a5d4cf594ad5
  have hBridge2 : q11EdgeS001G013082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082F03AtanDown = N3.frac (17485779793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17485779793 : Int) * (17485779793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305752494969287122849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanDown) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F03AtanDown ^ 2) = (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanDown) := pow_two q11EdgeS001G013082F03AtanDown
  have hBridge10 : (q11EdgeS001G013082F03AtanDown ^ 2) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (305752494969287122849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305752494969287122849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F03AtanP0 * (q11EdgeS001G013082F03AtanDown ^ 2)) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (305752494969287122849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (305752494969287122849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F03AtanP0 * (q11EdgeS001G013082F03AtanDown ^ 2)) = q11EdgeS001G013082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F03AtanDown ^ 2) 0 q11EdgeS001G013082F03AtanP0 q11EdgeS001G013082F03AtanP1 q11EdgeS001G013082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4582d88ddc049ec5 : q11EdgeS001G013082F03AtanP2 = N3.frac (93484588179943947365849797332892417876801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G013082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F03AtanP2_exact : (q11EdgeS001G013082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G013082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G013082F03AtanP2 = N3.frac (93484588179943947365849797332892417876801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4582d88ddc049ec5
  have hBridge2 : q11EdgeS001G013082F03AtanP1 = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3615a5d4cf594ad5
  have hBridge3 : q11EdgeS001G013082F03AtanDown = N3.frac (17485779793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17485779793 : Int) * (17485779793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305752494969287122849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanDown) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F03AtanDown ^ 2) = (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanDown) := pow_two q11EdgeS001G013082F03AtanDown
  have hBridge10 : (q11EdgeS001G013082F03AtanDown ^ 2) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (305752494969287122849 : Int) * (305752494969287122849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (93484588179943947365849797332892417876801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F03AtanP1 * (q11EdgeS001G013082F03AtanDown ^ 2)) = N3.frac (93484588179943947365849797332892417876801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93484588179943947365849797332892417876801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (93484588179943947365849797332892417876801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F03AtanP1 * (q11EdgeS001G013082F03AtanDown ^ 2)) = q11EdgeS001G013082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F03AtanDown ^ 2) 1 q11EdgeS001G013082F03AtanP1 q11EdgeS001G013082F03AtanP2 q11EdgeS001G013082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8f47ff8d3e595e03 : q11EdgeS001G013082F03AtanP3 = N3.frac (28583146077194190194974808192262847454211136086745454634126049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G013082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F03AtanP3_exact : (q11EdgeS001G013082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G013082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G013082F03AtanP3 = N3.frac (28583146077194190194974808192262847454211136086745454634126049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8f47ff8d3e595e03
  have hBridge2 : q11EdgeS001G013082F03AtanP2 = N3.frac (93484588179943947365849797332892417876801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4582d88ddc049ec5
  have hBridge3 : q11EdgeS001G013082F03AtanDown = N3.frac (17485779793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17485779793 : Int) * (17485779793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305752494969287122849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanDown) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F03AtanDown ^ 2) = (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanDown) := pow_two q11EdgeS001G013082F03AtanDown
  have hBridge10 : (q11EdgeS001G013082F03AtanDown ^ 2) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93484588179943947365849797332892417876801 : Int) * (305752494969287122849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (28583146077194190194974808192262847454211136086745454634126049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F03AtanP2 * (q11EdgeS001G013082F03AtanDown ^ 2)) = N3.frac (28583146077194190194974808192262847454211136086745454634126049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28583146077194190194974808192262847454211136086745454634126049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (28583146077194190194974808192262847454211136086745454634126049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F03AtanP2 * (q11EdgeS001G013082F03AtanDown ^ 2)) = q11EdgeS001G013082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F03AtanDown ^ 2) 2 q11EdgeS001G013082F03AtanP2 q11EdgeS001G013082F03AtanP3 q11EdgeS001G013082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f0cee9d68ae98c5c : q11EdgeS001G013082F03AtanP4 = N3.frac (8739368227173715597560131340701615283380695892744319464044995598656698004813993601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G013082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F03AtanP4_exact : (q11EdgeS001G013082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G013082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G013082F03AtanP4 = N3.frac (8739368227173715597560131340701615283380695892744319464044995598656698004813993601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f0cee9d68ae98c5c
  have hBridge2 : q11EdgeS001G013082F03AtanP3 = N3.frac (28583146077194190194974808192262847454211136086745454634126049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8f47ff8d3e595e03
  have hBridge3 : q11EdgeS001G013082F03AtanDown = N3.frac (17485779793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17485779793 : Int) * (17485779793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305752494969287122849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanDown) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F03AtanDown ^ 2) = (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanDown) := pow_two q11EdgeS001G013082F03AtanDown
  have hBridge10 : (q11EdgeS001G013082F03AtanDown ^ 2) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28583146077194190194974808192262847454211136086745454634126049 : Int) * (305752494969287122849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8739368227173715597560131340701615283380695892744319464044995598656698004813993601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F03AtanP3 * (q11EdgeS001G013082F03AtanDown ^ 2)) = N3.frac (8739368227173715597560131340701615283380695892744319464044995598656698004813993601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8739368227173715597560131340701615283380695892744319464044995598656698004813993601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8739368227173715597560131340701615283380695892744319464044995598656698004813993601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F03AtanP3 * (q11EdgeS001G013082F03AtanDown ^ 2)) = q11EdgeS001G013082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F03AtanDown ^ 2) 3 q11EdgeS001G013082F03AtanP3 q11EdgeS001G013082F03AtanP4 q11EdgeS001G013082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2166655b18c8f1ff : q11EdgeS001G013082F03AtanP5 = N3.frac (2672083639913679199635887082863137054221386167697092708290073640600991952075521687974625502926786889249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G013082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F03AtanP5_exact : (q11EdgeS001G013082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G013082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G013082F03AtanP5 = N3.frac (2672083639913679199635887082863137054221386167697092708290073640600991952075521687974625502926786889249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2166655b18c8f1ff
  have hBridge2 : q11EdgeS001G013082F03AtanP4 = N3.frac (8739368227173715597560131340701615283380695892744319464044995598656698004813993601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f0cee9d68ae98c5c
  have hBridge3 : q11EdgeS001G013082F03AtanDown = N3.frac (17485779793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17485779793 : Int) * (17485779793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305752494969287122849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanDown) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F03AtanDown ^ 2) = (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanDown) := pow_two q11EdgeS001G013082F03AtanDown
  have hBridge10 : (q11EdgeS001G013082F03AtanDown ^ 2) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8739368227173715597560131340701615283380695892744319464044995598656698004813993601 : Int) * (305752494969287122849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2672083639913679199635887082863137054221386167697092708290073640600991952075521687974625502926786889249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F03AtanP4 * (q11EdgeS001G013082F03AtanDown ^ 2)) = N3.frac (2672083639913679199635887082863137054221386167697092708290073640600991952075521687974625502926786889249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2672083639913679199635887082863137054221386167697092708290073640600991952075521687974625502926786889249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2672083639913679199635887082863137054221386167697092708290073640600991952075521687974625502926786889249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F03AtanP4 * (q11EdgeS001G013082F03AtanDown ^ 2)) = q11EdgeS001G013082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F03AtanDown ^ 2) 4 q11EdgeS001G013082F03AtanP4 q11EdgeS001G013082F03AtanP5 q11EdgeS001G013082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0ce2c2b09e6681e2 : q11EdgeS001G013082F03AtanP6 = N3.frac (816996239670221623348409817620834893948255817439097040480585706417915677825489592892018067133494066644548429578338020350401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G013082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F03AtanP6_exact : (q11EdgeS001G013082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G013082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G013082F03AtanP6 = N3.frac (816996239670221623348409817620834893948255817439097040480585706417915677825489592892018067133494066644548429578338020350401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0ce2c2b09e6681e2
  have hBridge2 : q11EdgeS001G013082F03AtanP5 = N3.frac (2672083639913679199635887082863137054221386167697092708290073640600991952075521687974625502926786889249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2166655b18c8f1ff
  have hBridge3 : q11EdgeS001G013082F03AtanDown = N3.frac (17485779793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17485779793 : Int) * (17485779793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (305752494969287122849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanDown) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082F03AtanDown ^ 2) = (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanDown) := pow_two q11EdgeS001G013082F03AtanDown
  have hBridge10 : (q11EdgeS001G013082F03AtanDown ^ 2) = N3.frac (305752494969287122849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2672083639913679199635887082863137054221386167697092708290073640600991952075521687974625502926786889249 : Int) * (305752494969287122849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (816996239670221623348409817620834893948255817439097040480585706417915677825489592892018067133494066644548429578338020350401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082F03AtanP5 * (q11EdgeS001G013082F03AtanDown ^ 2)) = N3.frac (816996239670221623348409817620834893948255817439097040480585706417915677825489592892018067133494066644548429578338020350401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (816996239670221623348409817620834893948255817439097040480585706417915677825489592892018067133494066644548429578338020350401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (816996239670221623348409817620834893948255817439097040480585706417915677825489592892018067133494066644548429578338020350401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082F03AtanP5 * (q11EdgeS001G013082F03AtanDown ^ 2)) = q11EdgeS001G013082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082F03AtanDown ^ 2) 5 q11EdgeS001G013082F03AtanP5 q11EdgeS001G013082F03AtanP6 q11EdgeS001G013082F03AtanP5_exact hBridge19
def q11EdgeS001G013082F03AtanSeries : QI := ⟨((2458628468068404212012812137272583137551302214345163888727409705730600395636163236746620552097159268671781601291227891987363412778170026077878769073083626346727 : Rat) / (45045 * 2 ^ 520)), ((2458628468209023375461895008042393561812815855147625817929915351908303107714555615314636717506659874073915397840550763311856423283383148492567002870281228986137 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G013082F03AtanShifted : QI := ⟨((2458628468068404212012812137272583137551302214345163888727409705730600395636163236746620552097159268671781601291227891987363412778170026077878769073083626346727 : Rat) / (45045 * 2 ^ 520)), ((2458628468209023375461895008042393561812815855147625817929915351908303107714555615314636717506659874073915397840550763311856423283383148492567002870281228986137 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G013082F03AtanPositive : QI := ⟨((4585379979217775667437962732530278910864249297482818840135716954380461863383278304777957519238413065350552005713170953749297116756737847676151760963291172174756077421770999307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4585379979220457765144226177378745187238873796699642710277361621603726380070553741081392809520660020222145205330238499113617371871708746505428678109417264955646608823613749749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G013082F03AtanValue : QI := ⟨((1709624520285 : Rat) / 1099511627776), ((1709624520287 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_10510b2484cb8c35 : q11EdgeS001G013082F03AtanSeries.lo = N3.frac (2458628468068404212012812137272583137551302214345163888727409705730600395636163236746620552097159268671781601291227891987363412778170026077878769073083626346727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_96cfed52e51d1bc4 : q11EdgeS001G013082F03AtanSeries.hi = N3.frac (2458628468209023375461895008042393561812815855147625817929915351908303107714555615314636717506659874073915397840550763311856423283383148492567002870281228986137) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F03AtanSeries_exact : atser q11EdgeS001G013082F03AtanRatio = q11EdgeS001G013082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G013082F03AtanRatio q11EdgeS001G013082F03AtanDown q11EdgeS001G013082F03AtanUp q11EdgeS001G013082F03AtanH0 q11EdgeS001G013082F03AtanP6 q11EdgeS001G013082F03AtanSeries
    q11EdgeS001G013082F03AtanDown_exact q11EdgeS001G013082F03AtanUp_exact q11EdgeS001G013082F03AtanH0_exact q11EdgeS001G013082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F03AtanDown = N3.frac (17485779793) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G013082F03AtanUp = N3.frac (8742889897) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G013082F03AtanH0 = N3.frac (8946741630728232036433526263285053308266347083715746938957575294623110833495547010539416109844753727442120135684620521829733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff1510c1901c2b52
  have hBridge7 : q11EdgeS001G013082F03AtanP6 = N3.frac (816996239670221623348409817620834893948255817439097040480585706417915677825489592892018067133494066644548429578338020350401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0ce2c2b09e6681e2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (17485779793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17485779793 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G013082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (17485779793 : Int) * (8946741630728232036433526263285053308266347083715746938957575294623110833495547010539416109844753727442120135684620521829733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (156440754019779587617284593322284582936611491698361287181125974570996812963135823472371680243542063094368853845632555741483460677985269 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanH0) = N3.frac (156440754019779587617284593322284582936611491698361287181125974570996812963135823472371680243542063094368853845632555741483460677985269) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17485779793 : Int) * (816996239670221623348409817620834893948255817439097040480585706417915677825489592892018067133494066644548429578338020350401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (14285816338582546245377281387637210124389709560171260038601528554087020372498844103723045949273767984018640243530786466766664585246993 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanP6) = N3.frac (14285816338582546245377281387637210124389709560171260038601528554087020372498844103723045949273767984018640243530786466766664585246993) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (14285816338582546245377281387637210124389709560171260038601528554087020372498844103723045949273767984018640243530786466766664585246993 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (14285816338582546245377281387637210124389709560171260038601528554087020372498844103723045949273767984018640243530786466766664585246993 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanP6) / (13 : Rat)) = N3.frac (14285816338582546245377281387637210124389709560171260038601528554087020372498844103723045949273767984018640243530786466766664585246993) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((156440754019779587617284593322284582936611491698361287181125974570996812963135823472371680243542063094368853845632555741483460677985269 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (14285816338582546245377281387637210124389709560171260038601528554087020372498844103723045949273767984018640243530786466766664585246993 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2458628468068404212012812137272583137551302214345163888727409705730600395636163236746620552097159268671781601291227891987363412778170026077878769073083626346727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanH0) - ((q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanP6) / (13 : Rat))) = N3.frac (2458628468068404212012812137272583137551302214345163888727409705730600395636163236746620552097159268671781601291227891987363412778170026077878769073083626346727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((156440754019779587617284593322284582936611491698361287181125974570996812963135823472371680243542063094368853845632555741483460677985269 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (14285816338582546245377281387637210124389709560171260038601528554087020372498844103723045949273767984018640243530786466766664585246993 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2458628468068404212012911137979809514596782678905180214593571726417852382468230745339500375148340685661420401999656359199492661955057694428093462058659388008217 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanH0) + ((q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanP6) / (13 : Rat))) = N3.frac (2458628468068404212012911137979809514596782678905180214593571726417852382468230745339500375148340685661420401999656359199492661955057694428093462058659388008217) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8742889897 : Int) * 1099511627776 - (17485779793 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G013082F03AtanUp - q11EdgeS001G013082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2458628468068404212012911137979809514596782678905180214593571726417852382468230745339500375148340685661420401999656359199492661955057694428093462058659388008217 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2458628468209023375461895008042393561812815855147625817929915351908303107714555615314636717506659874073915397840550763311856423283383148492567002870281228986137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanH0) + ((q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G013082F03AtanUp - q11EdgeS001G013082F03AtanDown)) = N3.frac (2458628468209023375461895008042393561812815855147625817929915351908303107714555615314636717506659874073915397840550763311856423283383148492567002870281228986137) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G013082F03AtanSeries.lo = N3.frac (2458628468068404212012812137272583137551302214345163888727409705730600395636163236746620552097159268671781601291227891987363412778170026077878769073083626346727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10510b2484cb8c35
  have hBridge52 : q11EdgeS001G013082F03AtanSeries.hi = N3.frac (2458628468209023375461895008042393561812815855147625817929915351908303107714555615314636717506659874073915397840550763311856423283383148492567002870281228986137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96cfed52e51d1bc4
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2458628468068404212012812137272583137551302214345163888727409705730600395636163236746620552097159268671781601291227891987363412778170026077878769073083626346727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2458628468068404212012812137272583137551302214345163888727409705730600395636163236746620552097159268671781601291227891987363412778170026077878769073083626346727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanH0) - ((q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanP6) / (13 : Rat))) = q11EdgeS001G013082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2458628468209023375461895008042393561812815855147625817929915351908303107714555615314636717506659874073915397840550763311856423283383148492567002870281228986137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2458628468209023375461895008042393561812815855147625817929915351908303107714555615314636717506659874073915397840550763311856423283383148492567002870281228986137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanH0) + ((q11EdgeS001G013082F03AtanDown * q11EdgeS001G013082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G013082F03AtanUp - q11EdgeS001G013082F03AtanDown)) = q11EdgeS001G013082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5e18be9634f2400e : q11EdgeS001G013082F03AtanShifted.lo = N3.frac (2458628468068404212012812137272583137551302214345163888727409705730600395636163236746620552097159268671781601291227891987363412778170026077878769073083626346727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_232bb4ef91d38508 : q11EdgeS001G013082F03AtanShifted.hi = N3.frac (2458628468209023375461895008042393561812815855147625817929915351908303107714555615314636717506659874073915397840550763311856423283383148492567002870281228986137) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F03AtanShifted_exact : atanS q11EdgeS001G013082F03AtanReduced = q11EdgeS001G013082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G013082F03AtanReduced q11EdgeS001G013082F03AtanRatio q11EdgeS001G013082F03AtanIndex q11EdgeS001G013082F03AtanSeries q11EdgeS001G013082F03AtanShifted
    q11EdgeS001G013082F03AtanIndex_exact q11EdgeS001G013082F03AtanRatio_exact q11EdgeS001G013082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F03AtanSeries.lo = N3.frac (2458628468068404212012812137272583137551302214345163888727409705730600395636163236746620552097159268671781601291227891987363412778170026077878769073083626346727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10510b2484cb8c35
  have hBridge5 : q11EdgeS001G013082F03AtanSeries.hi = N3.frac (2458628468209023375461895008042393561812815855147625817929915351908303107714555615314636717506659874073915397840550763311856423283383148492567002870281228986137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96cfed52e51d1bc4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2458628468068404212012812137272583137551302214345163888727409705730600395636163236746620552097159268671781601291227891987363412778170026077878769073083626346727 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2458628468068404212012812137272583137551302214345163888727409705730600395636163236746620552097159268671781601291227891987363412778170026077878769073083626346727 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G013082F03AtanSeries.lo) = N3.frac (2458628468068404212012812137272583137551302214345163888727409705730600395636163236746620552097159268671781601291227891987363412778170026077878769073083626346727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2458628468209023375461895008042393561812815855147625817929915351908303107714555615314636717506659874073915397840550763311856423283383148492567002870281228986137 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2458628468209023375461895008042393561812815855147625817929915351908303107714555615314636717506659874073915397840550763311856423283383148492567002870281228986137 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G013082F03AtanSeries.hi) = N3.frac (2458628468209023375461895008042393561812815855147625817929915351908303107714555615314636717506659874073915397840550763311856423283383148492567002870281228986137) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G013082F03AtanShifted.lo = N3.frac (2458628468068404212012812137272583137551302214345163888727409705730600395636163236746620552097159268671781601291227891987363412778170026077878769073083626346727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e18be9634f2400e
  have hBridge17 : q11EdgeS001G013082F03AtanShifted.hi = N3.frac (2458628468209023375461895008042393561812815855147625817929915351908303107714555615314636717506659874073915397840550763311856423283383148492567002870281228986137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_232bb4ef91d38508
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2458628468068404212012812137272583137551302214345163888727409705730600395636163236746620552097159268671781601291227891987363412778170026077878769073083626346727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2458628468068404212012812137272583137551302214345163888727409705730600395636163236746620552097159268671781601291227891987363412778170026077878769073083626346727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G013082F03AtanSeries.lo) = q11EdgeS001G013082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2458628468209023375461895008042393561812815855147625817929915351908303107714555615314636717506659874073915397840550763311856423283383148492567002870281228986137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2458628468209023375461895008042393561812815855147625817929915351908303107714555615314636717506659874073915397840550763311856423283383148492567002870281228986137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G013082F03AtanSeries.hi) = q11EdgeS001G013082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G013082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b33d19feb41781d8 : q11EdgeS001G013082F03AtanPositive.lo = N3.frac (4585379979217775667437962732530278910864249297482818840135716954380461863383278304777957519238413065350552005713170953749297116756737847676151760963291172174756077421770999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a27ad9df772a762a : q11EdgeS001G013082F03AtanPositive.hi = N3.frac (4585379979220457765144226177378745187238873796699642710277361621603726380070553741081392809520660020222145205330238499113617371871708746505428678109417264955646608823613749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082F03AtanPositive_exact : atanP q11EdgeS001G013082F03AtanMagnitude = q11EdgeS001G013082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G013082F03AtanMagnitude q11EdgeS001G013082F03AtanReduced q11EdgeS001G013082F03AtanShifted q11EdgeS001G013082F03AtanPositive
    q11EdgeS001G013082F03AtanReduced_exact q11EdgeS001G013082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F03AtanMagnitude = N3.frac (461878647691468664109) (7345359631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt7 : (1 : Int) * 7345359631250000000 < (461878647691468664109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454533288060218664108 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G013082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G013082F03AtanShifted.lo = N3.frac (2458628468068404212012812137272583137551302214345163888727409705730600395636163236746620552097159268671781601291227891987363412778170026077878769073083626346727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e18be9634f2400e
  have hBridge24 : q11EdgeS001G013082F03AtanShifted.hi = N3.frac (2458628468209023375461895008042393561812815855147625817929915351908303107714555615314636717506659874073915397840550763311856423283383148492567002870281228986137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_232bb4ef91d38508
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2458628468209023375461895008042393561812815855147625817929915351908303107714555615314636717506659874073915397840550763311856423283383148492567002870281228986137 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4585379979217775667437962732530278910864249297482818840135716954380461863383278304777957519238413065350552005713170953749297116756737847676151760963291172174756077421770999307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082F03AtanShifted.hi) = N3.frac (4585379979217775667437962732530278910864249297482818840135716954380461863383278304777957519238413065350552005713170953749297116756737847676151760963291172174756077421770999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2458628468068404212012812137272583137551302214345163888727409705730600395636163236746620552097159268671781601291227891987363412778170026077878769073083626346727 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4585379979220457765144226177378745187238873796699642710277361621603726380070553741081392809520660020222145205330238499113617371871708746505428678109417264955646608823613749749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082F03AtanShifted.lo) = N3.frac (4585379979220457765144226177378745187238873796699642710277361621603726380070553741081392809520660020222145205330238499113617371871708746505428678109417264955646608823613749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G013082F03AtanPositive.lo = N3.frac (4585379979217775667437962732530278910864249297482818840135716954380461863383278304777957519238413065350552005713170953749297116756737847676151760963291172174756077421770999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b33d19feb41781d8
  have hBridge46 : q11EdgeS001G013082F03AtanPositive.hi = N3.frac (4585379979220457765144226177378745187238873796699642710277361621603726380070553741081392809520660020222145205330238499113617371871708746505428678109417264955646608823613749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a27ad9df772a762a
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4585379979217775667437962732530278910864249297482818840135716954380461863383278304777957519238413065350552005713170953749297116756737847676151760963291172174756077421770999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4585379979217775667437962732530278910864249297482818840135716954380461863383278304777957519238413065350552005713170953749297116756737847676151760963291172174756077421770999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082F03AtanShifted.hi) = q11EdgeS001G013082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4585379979220457765144226177378745187238873796699642710277361621603726380070553741081392809520660020222145205330238499113617371871708746505428678109417264955646608823613749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4585379979220457765144226177378745187238873796699642710277361621603726380070553741081392809520660020222145205330238499113617371871708746505428678109417264955646608823613749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082F03AtanShifted.lo) = q11EdgeS001G013082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G013082F03AtanValue_exact : atanI q11EdgeS001G013082F03AtanArgument = q11EdgeS001G013082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G013082F03AtanArgument q11EdgeS001G013082F03AtanMagnitude q11EdgeS001G013082F03AtanPositive q11EdgeS001G013082F03AtanValue
    q11EdgeS001G013082F03AtanMagnitude_exact q11EdgeS001G013082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F03AtanArgument = N3.frac (461878647691468664109) (7345359631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt7 : (0 : Int) * 7345359631250000000 ≤ (461878647691468664109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 461878647691468664109 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G013082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082F03AtanPositive.lo = N3.frac (4585379979217775667437962732530278910864249297482818840135716954380461863383278304777957519238413065350552005713170953749297116756737847676151760963291172174756077421770999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b33d19feb41781d8
  have hBridge10 : q11EdgeS001G013082F03AtanPositive.hi = N3.frac (4585379979220457765144226177378745187238873796699642710277361621603726380070553741081392809520660020222145205330238499113617371871708746505428678109417264955646608823613749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a27ad9df772a762a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1709624520285 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4585379979217775667437962732530278910864249297482818840135716954380461863383278304777957519238413065350552005713170953749297116756737847676151760963291172174756077421770999307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1381225967615965650306534322389754498532689485296211017468260435975259369905557151932700818383415409510881198331865599789531861595004820251789085557945677760112748749737951232 rfl
  have hInt13 : (4585379979217775667437962732530278910864249297482818840135716954380461863383278304777957519238413065350552005713170953749297116756737847676151760963291172174756077421770999307 : Int) * 1099511627776 < ((1709624520285 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1567771631037668560388348275482229577699283333983986051377236757542547567275414154561637207792991645666352615398653268182671964827183330349954584947323160639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G013082F03AtanPositive.lo) = N3.frac (1709624520285) 1099511627776 := root129_rdn_cert (1709624520285 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1709624520287 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4585379979220457765144226177378745187238873796699642710277361621603726380070553741081392809520660020222145205330238499113617371871708746505428678109417264955646608823613749749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1381225983830327595634008918222645536959567290147785693064166001905582549175326124354786617891660327787684059865833385046571033820892566050230141116427527865878453218101428223 rfl
  have hInt17 : (4585379979220457765144226177378745187238873796699642710277361621603726380070553741081392809520660020222145205330238499113617371871708746505428678109417264955646608823613749749 : Int) * 1099511627776 ≤ (1709624520287 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1567771614823306615060873679649338539272405529132411375781331191612224388005645182139551408284746727389549753864685482925632792601295584551513529388841310534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G013082F03AtanPositive.hi) = N3.frac (1709624520287) 1099511627776 := root129_rup_cert (1709624520287 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G013082F03AtanValue.lo = N3.frac (1709624520285) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G013082F03AtanValue.hi = N3.frac (1709624520287) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1709624520285 : Int) * 1099511627776 = (1709624520285 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G013082F03AtanPositive.lo) = q11EdgeS001G013082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1709624520287 : Int) * 1099511627776 = (1709624520287 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G013082F03AtanPositive.hi) = q11EdgeS001G013082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G013082F03 : EV := ⟨⟨((2596295948099 : Rat) / 549755813888), ((5192591896205 : Rat) / 1099511627776)⟩, ⟨((3904221228101 : Rat) / 2199023255552), ((3904221228103 : Rat) / 2199023255552)⟩, ⟨((1709624520285 : Rat) / 1099511627776), ((1709624520287 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G013082F03AtU_exact : edge q11EdgeS001G013082F03U q11EdgeS001G013082Y = q11EdgeS001G013082F03 := by
  refine q11Edge082_exact q11EdgeS001G013082F03U q11EdgeS001G013082Y q11EdgeS001G013082F03LogArgument q11EdgeS001G013082F03AtanArgument q11EdgeS001G013082F03LogValue q11EdgeS001G013082F03AtanValue q11EdgeS001G013082F03
    q11EdgeS001G013082F03LogArgument_exact q11EdgeS001G013082F03AtanArgument_exact q11EdgeS001G013082F03LogValue_exact q11EdgeS001G013082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082F03U = N3.frac (461878647691468664109) (78256693740363205000) := rfl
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
  have hInt18 : (0 : Int) * 78256693740363205000 ≤ (461878647691468664109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 461878647691468664109 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G013082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15651338748072641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15651338748072640 rfl
  have hInt22 : (0 : Int) * 15651338748072641 ≤ (1469071926250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1469071926250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G013082F03LogValue.lo = N3.frac (3904221228101) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G013082F03LogValue.hi = N3.frac (3904221228103) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3904221228101 : Int) * (2199023255552 : Int) = (3904221228101 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F03LogValue.lo) = N3.frac (3904221228101) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3904221228103 : Int) * (2199023255552 : Int) = (3904221228103 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F03LogValue.hi) = N3.frac (3904221228103) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G013082F03AtanValue.lo = N3.frac (1709624520285) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G013082F03AtanValue.hi = N3.frac (1709624520287) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3904221228101 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705197972549 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F03LogValue.lo) - (1 : Rat)) = N3.frac (1705197972549) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (461878647691468664109 : Int) * (1705197972549 : Int) * (172088289437669314886012764160000 : Int) = (787594533607166225322832283543841 : Int) * 78256693740363205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F03LogValue.lo) - (1 : Rat))) = N3.frac (787594533607166225322832283543841) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1469071926250000 : Int) * (1709624520285 : Int) * (1075551808985433218037579776 : Int) = (156972586698707321811328125 : Int) * 15651338748072641 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G013082Y * q11EdgeS001G013082F03AtanValue.lo) = N3.frac (156972586698707321811328125) (1075551808985433218037579776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((787594533607166225322832283543841 : Int) * 1075551808985433218037579776 + (156972586698707321811328125 : Int) * 172088289437669314886012764160000) * (172088289437669314886012764160000 : Int) = (812710147478959396812644783543841 : Int) * 172088289437669314886012764160000 * 1075551808985433218037579776 := rfl
  have hBridge57 : ((q11EdgeS001G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F03AtanValue.lo)) = N3.frac (812710147478959396812644783543841) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3904221228103 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705197972551 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F03LogValue.hi) - (1 : Rat)) = N3.frac (1705197972551) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (461878647691468664109 : Int) * (1705197972551 : Int) * (172088289437669314886012764160000 : Int) = (787594533608089982618215220872059 : Int) * 78256693740363205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F03LogValue.hi) - (1 : Rat))) = N3.frac (787594533608089982618215220872059) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1469071926250000 : Int) * (1709624520287 : Int) * (1075551808985433218037579776 : Int) = (156972586698890955802109375 : Int) * 15651338748072641 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G013082Y * q11EdgeS001G013082F03AtanValue.hi) = N3.frac (156972586698890955802109375) (1075551808985433218037579776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((787594533608089982618215220872059 : Int) * 1075551808985433218037579776 + (156972586698890955802109375 : Int) * 172088289437669314886012764160000) * (172088289437669314886012764160000 : Int) = (812710147479912535546552720872059 : Int) * 172088289437669314886012764160000 * 1075551808985433218037579776 := rfl
  have hBridge77 : ((q11EdgeS001G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F03AtanValue.hi)) = N3.frac (812710147479912535546552720872059) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172088289437669314886012764160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5192591896198 : Int) * 172088289437669314886012764160000 ≤ (812710147478959396812644783543841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46106186441604776758021105647616 rfl
  have hInt80 : (812710147478959396812644783543841 : Int) * 1099511627776 < ((5192591896198 : Int)+1) * 172088289437669314886012764160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125982102996064538127991658512383 rfl
  have hBridge81 : (rdn ((q11EdgeS001G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F03AtanValue.lo))) = N3.frac (5192591896198) 1099511627776 := root129_rdn_cert (5192591896198 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172088289437669314886012764160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5192591896205 : Int)-1) * 172088289437669314886012764160000 < (812710147479912535546552720872059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61563570631060784917510078070783 rfl
  have hInt84 : (812710147479912535546552720872059 : Int) * 1099511627776 ≤ (5192591896205 : Int) * 172088289437669314886012764160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110524718806608529968502686089216 rfl
  have hBridge85 : (rup ((q11EdgeS001G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F03AtanValue.hi))) = N3.frac (5192591896205) 1099511627776 := root129_rup_cert (5192591896205 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G013082F03.g.lo = N3.frac (2596295948099) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5192591896198 : Int) * 549755813888 = (2596295948099 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F03AtanValue.lo))) = q11EdgeS001G013082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G013082F03.g.hi = N3.frac (5192591896205) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5192591896205 : Int) * 1099511627776 = (5192591896205 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G013082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082F03AtanValue.hi))) = q11EdgeS001G013082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G013082F03.l.lo = N3.frac (3904221228101) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3904221228101 : Int) * 2199023255552 = (3904221228101 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F03LogValue.lo) = q11EdgeS001G013082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G013082F03.l.hi = N3.frac (3904221228103) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3904221228103 : Int) * 2199023255552 = (3904221228103 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082F03LogValue.hi) = q11EdgeS001G013082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G013082F03.a.lo = N3.frac (1709624520285) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1709624520285 : Int) * 1099511627776 = (1709624520285 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G013082F03AtanValue.lo = q11EdgeS001G013082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G013082F03.a.hi = N3.frac (1709624520287) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1709624520287 : Int) * 1099511627776 = (1709624520287 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G013082F03AtanValue.hi = q11EdgeS001G013082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G013082F03_exact : edge (q11EdgeS001G013082X + frequencyEdge 3) q11EdgeS001G013082Y = q11EdgeS001G013082F03 := by
  rw [q11EdgeS001G013082F03U_exact]
  exact q11EdgeS001G013082F03AtU_exact

end Li2Lean.P0.Q11Data
end
