/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G026.Coordinates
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
def q11EdgeS004G026082F03U : Rat := ((32933193748708538201781 : Rat) / 6015342333485144845000)
def q11EdgeS004G026082F03LogArgument : Rat := ((1111218034145122379667050909713759053071571961 : Rat) / 36184343389018507536765812290630074025000000)
def q11EdgeS004G026082F03AtanArgument : Rat := ((32933193748708538201781 : Rat) / 5159727091150000000000)
theorem q11EdgeS004G026082F03U_exact : q11EdgeS004G026082X + frequencyEdge 3 = q11EdgeS004G026082F03U := by
  have hBridge1 : q11EdgeS004G026082X = N3.frac (11879495581510531244281) (6015342333485144845000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11879495581510531244281 : Int) * 2 + (7 : Int) * 6015342333485144845000) * (6015342333485144845000 : Int) = (32933193748708538201781 : Int) * 6015342333485144845000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G026082X + frequencyEdge 3) = N3.frac (32933193748708538201781) (6015342333485144845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G026082F03U = N3.frac (32933193748708538201781) (6015342333485144845000) := rfl
  have hInt9 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32933193748708538201781 : Int) * 6015342333485144845000 = (32933193748708538201781 : Int) * 6015342333485144845000 := rfl
  have hBridge12 : (q11EdgeS004G026082X + frequencyEdge 3) = q11EdgeS004G026082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G026082F03LogArgument_exact : q11EdgeS004G026082F03U ^ 2 + q11EdgeS004G026082Y ^ 2 = q11EdgeS004G026082F03LogArgument := by
  have hBridge1 : q11EdgeS004G026082F03U = N3.frac (32933193748708538201781) (6015342333485144845000) := rfl
  have hInt2 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32933193748708538201781 : Int) * (32933193748708538201781 : Int) * (36184343389018507536765812290630074025000000 : Int) = (1084595250489975139258728409713759053071571961 : Int) * 6015342333485144845000 * 6015342333485144845000 := rfl
  have hBridge6 : (q11EdgeS004G026082F03U * q11EdgeS004G026082F03U) = N3.frac (1084595250489975139258728409713759053071571961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F03U ^ 2) = (q11EdgeS004G026082F03U * q11EdgeS004G026082F03U) := pow_two q11EdgeS004G026082F03U
  have hBridge8 : (q11EdgeS004G026082F03U ^ 2) = N3.frac (1084595250489975139258728409713759053071571961) (36184343389018507536765812290630074025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
  have hInt10 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1447373735560740301470632491625202961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1031945418230000000 : Int) * (1031945418230000000 : Int) * (1447373735560740301470632491625202961 : Int) = (1064911346205889616332900000000000000 : Int) * 1203068466697028969 * 1203068466697028969 := rfl
  have hBridge14 : (q11EdgeS004G026082Y * q11EdgeS004G026082Y) = N3.frac (1064911346205889616332900000000000000) (1447373735560740301470632491625202961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G026082Y ^ 2) = (q11EdgeS004G026082Y * q11EdgeS004G026082Y) := pow_two q11EdgeS004G026082Y
  have hBridge16 : (q11EdgeS004G026082Y ^ 2) = N3.frac (1064911346205889616332900000000000000) (1447373735560740301470632491625202961) := hBridge15.trans hBridge14
  have hInt17 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1447373735560740301470632491625202961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1084595250489975139258728409713759053071571961 : Int) * 1447373735560740301470632491625202961 + (1064911346205889616332900000000000000 : Int) * 36184343389018507536765812290630074025000000) * (36184343389018507536765812290630074025000000 : Int) = (1111218034145122379667050909713759053071571961 : Int) * 36184343389018507536765812290630074025000000 * 1447373735560740301470632491625202961 := rfl
  have hBridge21 : ((q11EdgeS004G026082F03U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = N3.frac (1111218034145122379667050909713759053071571961) (36184343389018507536765812290630074025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G026082F03LogArgument = N3.frac (1111218034145122379667050909713759053071571961) (36184343389018507536765812290630074025000000) := rfl
  have hInt23 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1111218034145122379667050909713759053071571961 : Int) * 36184343389018507536765812290630074025000000 = (1111218034145122379667050909713759053071571961 : Int) * 36184343389018507536765812290630074025000000 := rfl
  have hBridge26 : ((q11EdgeS004G026082F03U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = q11EdgeS004G026082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G026082F03AtanArgument_exact : q11EdgeS004G026082F03U / q11EdgeS004G026082Y = q11EdgeS004G026082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G026082F03U = N3.frac (32933193748708538201781) (6015342333485144845000) := rfl
  have hBridge2 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1031945418230000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32933193748708538201781 : Int) * 1203068466697028969 * (5159727091150000000000 : Int) = (32933193748708538201781 : Int) * 6015342333485144845000 * (1031945418230000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G026082F03U / q11EdgeS004G026082Y) = N3.frac (32933193748708538201781) (5159727091150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G026082F03AtanArgument = N3.frac (32933193748708538201781) (5159727091150000000000) := rfl
  have hInt10 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (32933193748708538201781 : Int) * 5159727091150000000000 = (32933193748708538201781 : Int) * 5159727091150000000000 := rfl
  have hBridge13 : (q11EdgeS004G026082F03U / q11EdgeS004G026082Y) = q11EdgeS004G026082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G026082F03LogK : Int := 5
def q11EdgeS004G026082F03LogDown : Rat := ((131898071607 : Rat) / 137438953472)
def q11EdgeS004G026082F03LogUp : Rat := ((1055184572857 : Rat) / 1099511627776)
def q11EdgeS004G026082F03LogY : Rat := ((-5540881865 : Rat) / 269337025079)
theorem q11EdgeS004G026082F03LogK_exact : logRed q11EdgeS004G026082F03LogArgument = q11EdgeS004G026082F03LogK := by
  have hBridge1 : q11EdgeS004G026082F03LogArgument = N3.frac (1111218034145122379667050909713759053071571961) (36184343389018507536765812290630074025000000) := rfl
  have hInt2 : (36184343389018507536765812290630074025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11090614715479457575409973477024195280093641 : Int) * 1111218034145122379667050909713759053071571961 + (-340591812019345776785436708783736821922031006 : Int) * 36184343389018507536765812290630074025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G026082F03LogArgument.num = (1111218034145122379667050909713759053071571961 : Int) ∧ q11EdgeS004G026082F03LogArgument.den = (36184343389018507536765812290630074025000000 : Nat) := N3.canonical hInt2 (11090614715479457575409973477024195280093641) (-340591812019345776785436708783736821922031006) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1111218034145122379667050909713759053071571961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1111218034145122379667050909713759053071571961 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1111218034145122379667050909713759053071571961 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 36184343389018507536765812290630074025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (36184343389018507536765812290630074025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 36184343389018507536765812290630074025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1157898988448592241176505993300162368800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1111218034145122379667050909713759053071571961 : Int) * 1 * (1157898988448592241176505993300162368800000000 : Int) = (1111218034145122379667050909713759053071571961 : Int) * 36184343389018507536765812290630074025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G026082F03LogArgument / pow2z (5 : Int)) = N3.frac (1111218034145122379667050909713759053071571961) (1157898988448592241176505993300162368800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1157898988448592241176505993300162368800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1157898988448592241176505993300162368799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1111218034145122379667050909713759053071571961 : Int) * 3 ≤ (4 : Int) * 1157898988448592241176505993300162368800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1297941851359001825704871244059372315985284117 rfl
  have hBridge42 : (q11EdgeS004G026082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1157898988448592241176505993300162368800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1157898988448592241176505993300162368799999999 rfl
  have hInt45 : (2 : Int) * 1157898988448592241176505993300162368800000000 ≤ (1111218034145122379667050909713759053071571961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1017856125538182656648140742540952421614715883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G026082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G026082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G026082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1111218034145122379667050909713759053071571961 : Int) - (Nat.log2 36184343389018507536765812290630074025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G026082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G026082F03LogDown_exact : rdn (q11EdgeS004G026082F03LogArgument / pow2z q11EdgeS004G026082F03LogK) = q11EdgeS004G026082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G026082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G026082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F03LogArgument = N3.frac (1111218034145122379667050909713759053071571961) (36184343389018507536765812290630074025000000) := rfl
  have hInt10 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1157898988448592241176505993300162368800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1111218034145122379667050909713759053071571961 : Int) * 1 * (1157898988448592241176505993300162368800000000 : Int) = (1111218034145122379667050909713759053071571961 : Int) * 36184343389018507536765812290630074025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F03LogArgument / pow2z q11EdgeS004G026082F03LogK) = N3.frac (1111218034145122379667050909713759053071571961) (1157898988448592241176505993300162368800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1157898988448592241176505993300162368800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1055184572856 : Int) * 1157898988448592241176505993300162368800000000 ≤ (1111218034145122379667050909713759053071571961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 427974158098619209880999748907318177430388736 rfl
  have hInt18 : (1111218034145122379667050909713759053071571961 : Int) * 1099511627776 < ((1055184572856 : Int)+1) * 1157898988448592241176505993300162368800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 729924830349973031295506244392844191369611263 rfl
  have hBridge19 : (rdn (q11EdgeS004G026082F03LogArgument / pow2z q11EdgeS004G026082F03LogK)) = N3.frac (1055184572856) 1099511627776 := root129_rdn_cert (1055184572856 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082F03LogDown = N3.frac (131898071607) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1055184572856 : Int) * 137438953472 = (131898071607 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G026082F03LogArgument / pow2z q11EdgeS004G026082F03LogK)) = q11EdgeS004G026082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082F03LogUp_exact : rup (q11EdgeS004G026082F03LogArgument / pow2z q11EdgeS004G026082F03LogK) = q11EdgeS004G026082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G026082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G026082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F03LogArgument = N3.frac (1111218034145122379667050909713759053071571961) (36184343389018507536765812290630074025000000) := rfl
  have hInt10 : (36184343389018507536765812290630074025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1157898988448592241176505993300162368800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1111218034145122379667050909713759053071571961 : Int) * 1 * (1157898988448592241176505993300162368800000000 : Int) = (1111218034145122379667050909713759053071571961 : Int) * 36184343389018507536765812290630074025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F03LogArgument / pow2z q11EdgeS004G026082F03LogK) = N3.frac (1111218034145122379667050909713759053071571961) (1157898988448592241176505993300162368800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1157898988448592241176505993300162368800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1055184572857 : Int)-1) * 1157898988448592241176505993300162368800000000 < (1111218034145122379667050909713759053071571961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 427974158098619209880999748907318177430388735 rfl
  have hInt18 : (1111218034145122379667050909713759053071571961 : Int) * 1099511627776 ≤ (1055184572857 : Int) * 1157898988448592241176505993300162368800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 729924830349973031295506244392844191369611264 rfl
  have hBridge19 : (rup (q11EdgeS004G026082F03LogArgument / pow2z q11EdgeS004G026082F03LogK)) = N3.frac (1055184572857) 1099511627776 := root129_rup_cert (1055184572857 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082F03LogUp = N3.frac (1055184572857) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1055184572857 : Int) * 1099511627776 = (1055184572857 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G026082F03LogArgument / pow2z q11EdgeS004G026082F03LogK)) = q11EdgeS004G026082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082F03LogY_exact : logCoordinate q11EdgeS004G026082F03LogDown = q11EdgeS004G026082F03LogY := by
  have hBridge1 : q11EdgeS004G026082F03LogDown = N3.frac (131898071607) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((131898071607 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-5540881865 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G026082F03LogDown - (1 : Rat)) = N3.frac (-5540881865) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((131898071607 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (269337025079 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G026082F03LogDown + (1 : Rat)) = N3.frac (269337025079) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-5540881865 : Int) * 137438953472 * (269337025079 : Int) = (-5540881865 : Int) * 137438953472 * (269337025079 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G026082F03LogDown - (1 : Rat)) / (q11EdgeS004G026082F03LogDown + (1 : Rat))) = N3.frac (-5540881865) (269337025079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G026082F03LogDown = ((q11EdgeS004G026082F03LogDown - (1 : Rat)) / (q11EdgeS004G026082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G026082F03LogDown = N3.frac (-5540881865) (269337025079) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G026082F03LogY = N3.frac (-5540881865) (269337025079) := rfl
  have hInt23 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-5540881865 : Int) * 269337025079 = (-5540881865 : Int) * 269337025079 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G026082F03LogDown = q11EdgeS004G026082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G026082F03LogH0 : Rat := ((1392371425174187526043674254224075960338741911086856962369180304961086364281264083957356189422115036504733200882622268 : Rat) / 1392174976757419734472264633233928054312676873017403700435402141874914166853210194640570897111869393006175230586860293)
def q11EdgeS004G026082F03LogH1 : Rat := ((6398685302386944743418407147373094060464719136594603929519995089868148204930508341888511094151 : Rat) / 19191181184296898096507418983797764112784451302080624584403121071442725910567432060110554646773)
def q11EdgeS004G026082F03LogH2 : Rat := ((264631109919196394617847252926591342142444582362090496147715834577944928 : Rat) / 1322755549400620244961431044865771451838738981517861789120171951558630265)
def q11EdgeS004G026082F03LogH3 : Rat := ((521149605199084824341077060719954061098347568719 : Rat) / 3646846385675951443376018565417271846129741106133)
def q11EdgeS004G026082F03LogH4 : Rat := ((798243076209041597422676 : Rat) / 7181700874762181620667859)
def q11EdgeS004G026082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082F03LogP1 : Rat := ((30701371841885878225 : Rat) / 72542433078405874956241)
def q11EdgeS004G026082F03LogP2 : Rat := ((942574232973743082864924904679529150625 : Rat) / 5262404596934994867786462576359699633664850081)
def q11EdgeS004G026082F03LogP3 : Rat := ((28938322015107255565075251068962112983452818028416432640625 : Rat) / 381747633304652307348176347724609365610025680091735004075085700305521)
def q11EdgeS004G026082F03LogP4 : Rat := ((888446184666040101941613494959248800054440355611752039700819196549133937890625 : Rat) / 27692902141842565795826001419621593236341199570101911377205080911172764661713466176205706561)
def q11EdgeS004G026082F03LogP5 : Rat := ((27276516676936904703806995803534332169054980175118277925942752231636116294577550211076432119140625 : Rat) / 2008910500371457048300526166282724465097657825421938961667246957972459115228297539163882968415395949503860361597201)
def q11EdgeS004G026082F03LogP6 : Rat := ((837426481050041252385108310037436806116782462837672372524894665956483816963521052590039516667168706519177910400390625 : Rat) / 145731255533703283529122683593476826618017465817119786241431790446644260769009877136144511151330917355289301599937402704538516392743081441)
theorem q11EdgeS004G026082F03LogH6_exact : hsum (q11EdgeS004G026082F03LogY ^ 2) 6 0 = q11EdgeS004G026082F03LogH6 := by
  have hBridge1 : q11EdgeS004G026082F03LogY = N3.frac (-5540881865) (269337025079) := rfl
  have hInt2 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5540881865 : Int) * (-5540881865 : Int) * (72542433078405874956241 : Int) = (30701371841885878225 : Int) * 269337025079 * 269337025079 := rfl
  have hBridge6 : (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) = N3.frac (30701371841885878225) (72542433078405874956241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F03LogY ^ 2) = (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) := pow_two q11EdgeS004G026082F03LogY
  have hBridge8 : (q11EdgeS004G026082F03LogY ^ 2) = N3.frac (30701371841885878225) (72542433078405874956241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G026082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G026082F03LogH5_exact : hsum (q11EdgeS004G026082F03LogY ^ 2) 5 1 = q11EdgeS004G026082F03LogH5 := by
  have hBridge1 : q11EdgeS004G026082F03LogY = N3.frac (-5540881865) (269337025079) := rfl
  have hInt2 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5540881865 : Int) * (-5540881865 : Int) * (72542433078405874956241 : Int) = (30701371841885878225 : Int) * 269337025079 * 269337025079 := rfl
  have hBridge6 : (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) = N3.frac (30701371841885878225) (72542433078405874956241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F03LogY ^ 2) = (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) := pow_two q11EdgeS004G026082F03LogY
  have hBridge8 : (q11EdgeS004G026082F03LogY ^ 2) = N3.frac (30701371841885878225) (72542433078405874956241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30701371841885878225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 72542433078405874956241 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G026082F03LogY ^ 2) * q11EdgeS004G026082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082F03LogY ^ 2) * q11EdgeS004G026082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082F03LogY ^ 2) * q11EdgeS004G026082F03LogH6)) = q11EdgeS004G026082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F03LogY ^ 2) 5 0 q11EdgeS004G026082F03LogH6 q11EdgeS004G026082F03LogH5 q11EdgeS004G026082F03LogH6_exact hBridge32
theorem q11EdgeS004G026082F03LogH4_exact : hsum (q11EdgeS004G026082F03LogY ^ 2) 4 2 = q11EdgeS004G026082F03LogH4 := by
  have hBridge1 : q11EdgeS004G026082F03LogY = N3.frac (-5540881865) (269337025079) := rfl
  have hInt2 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5540881865 : Int) * (-5540881865 : Int) * (72542433078405874956241 : Int) = (30701371841885878225 : Int) * 269337025079 * 269337025079 := rfl
  have hBridge6 : (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) = N3.frac (30701371841885878225) (72542433078405874956241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F03LogY ^ 2) = (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) := pow_two q11EdgeS004G026082F03LogY
  have hBridge8 : (q11EdgeS004G026082F03LogY ^ 2) = N3.frac (30701371841885878225) (72542433078405874956241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F03LogH4 = N3.frac (798243076209041597422676) (7181700874762181620667859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (797966763862464624518651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30701371841885878225 : Int) * (1 : Int) * (797966763862464624518651 : Int) = (30701371841885878225 : Int) * 72542433078405874956241 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G026082F03LogY ^ 2) * q11EdgeS004G026082F03LogH5) = N3.frac (30701371841885878225) (797966763862464624518651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (797966763862464624518651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7181700874762181620667859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 797966763862464624518651 + (30701371841885878225 : Int) * 9) * (7181700874762181620667859 : Int) = (798243076209041597422676 : Int) * 9 * 797966763862464624518651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082F03LogY ^ 2) * q11EdgeS004G026082F03LogH5)) = N3.frac (798243076209041597422676) (7181700874762181620667859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7181700874762181620667859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7181700874762181620667859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (798243076209041597422676 : Int) * 7181700874762181620667859 = (798243076209041597422676 : Int) * 7181700874762181620667859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082F03LogY ^ 2) * q11EdgeS004G026082F03LogH5)) = q11EdgeS004G026082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F03LogY ^ 2) 4 1 q11EdgeS004G026082F03LogH5 q11EdgeS004G026082F03LogH4 q11EdgeS004G026082F03LogH5_exact hBridge32
theorem q11EdgeS004G026082F03LogH3_exact : hsum (q11EdgeS004G026082F03LogY ^ 2) 3 3 = q11EdgeS004G026082F03LogH3 := by
  have hBridge1 : q11EdgeS004G026082F03LogY = N3.frac (-5540881865) (269337025079) := rfl
  have hInt2 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5540881865 : Int) * (-5540881865 : Int) * (72542433078405874956241 : Int) = (30701371841885878225 : Int) * 269337025079 * 269337025079 := rfl
  have hBridge6 : (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) = N3.frac (30701371841885878225) (72542433078405874956241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F03LogY ^ 2) = (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) := pow_two q11EdgeS004G026082F03LogY
  have hBridge8 : (q11EdgeS004G026082F03LogY ^ 2) = N3.frac (30701371841885878225) (72542433078405874956241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F03LogH3 = N3.frac (521149605199084824341077060719954061098347568719) (3646846385675951443376018565417271846129741106133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F03LogH4 = N3.frac (798243076209041597422676) (7181700874762181620667859) := rfl
  have hInt19 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7181700874762181620667859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (520978055096564491910859795059610263732820158019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30701371841885878225 : Int) * (798243076209041597422676 : Int) * (520978055096564491910859795059610263732820158019 : Int) = (24507157502904632888180808620542480789630100 : Int) * 72542433078405874956241 * 7181700874762181620667859 := rfl
  have hBridge23 : ((q11EdgeS004G026082F03LogY ^ 2) * q11EdgeS004G026082F03LogH4) = N3.frac (24507157502904632888180808620542480789630100) (520978055096564491910859795059610263732820158019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (520978055096564491910859795059610263732820158019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3646846385675951443376018565417271846129741106133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 520978055096564491910859795059610263732820158019 + (24507157502904632888180808620542480789630100 : Int) * 7) * (3646846385675951443376018565417271846129741106133 : Int) = (521149605199084824341077060719954061098347568719 : Int) * 7 * 520978055096564491910859795059610263732820158019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082F03LogY ^ 2) * q11EdgeS004G026082F03LogH4)) = N3.frac (521149605199084824341077060719954061098347568719) (3646846385675951443376018565417271846129741106133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3646846385675951443376018565417271846129741106133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3646846385675951443376018565417271846129741106133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (521149605199084824341077060719954061098347568719 : Int) * 3646846385675951443376018565417271846129741106133 = (521149605199084824341077060719954061098347568719 : Int) * 3646846385675951443376018565417271846129741106133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082F03LogY ^ 2) * q11EdgeS004G026082F03LogH4)) = q11EdgeS004G026082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F03LogY ^ 2) 3 2 q11EdgeS004G026082F03LogH4 q11EdgeS004G026082F03LogH3 q11EdgeS004G026082F03LogH4_exact hBridge32
theorem q11EdgeS004G026082F03LogH2_exact : hsum (q11EdgeS004G026082F03LogY ^ 2) 2 4 = q11EdgeS004G026082F03LogH2 := by
  have hBridge1 : q11EdgeS004G026082F03LogY = N3.frac (-5540881865) (269337025079) := rfl
  have hInt2 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5540881865 : Int) * (-5540881865 : Int) * (72542433078405874956241 : Int) = (30701371841885878225 : Int) * 269337025079 * 269337025079 := rfl
  have hBridge6 : (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) = N3.frac (30701371841885878225) (72542433078405874956241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F03LogY ^ 2) = (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) := pow_two q11EdgeS004G026082F03LogY
  have hBridge8 : (q11EdgeS004G026082F03LogY ^ 2) = N3.frac (30701371841885878225) (72542433078405874956241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F03LogH2 = N3.frac (264631109919196394617847252926591342142444582362090496147715834577944928) (1322755549400620244961431044865771451838738981517861789120171951558630265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F03LogH3 = N3.frac (521149605199084824341077060719954061098347568719) (3646846385675951443376018565417271846129741106133) := rfl
  have hInt19 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3646846385675951443376018565417271846129741106133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (264551109880124048992286208973154290367747796303572357824034390311726053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30701371841885878225 : Int) * (521149605199084824341077060719954061098347568719 : Int) * (264551109880124048992286208973154290367747796303572357824034390311726053 : Int) = (16000007814469125112208790687410354939357211703627664736288853243775 : Int) * 72542433078405874956241 * 3646846385675951443376018565417271846129741106133 := rfl
  have hBridge23 : ((q11EdgeS004G026082F03LogY ^ 2) * q11EdgeS004G026082F03LogH3) = N3.frac (16000007814469125112208790687410354939357211703627664736288853243775) (264551109880124048992286208973154290367747796303572357824034390311726053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (264551109880124048992286208973154290367747796303572357824034390311726053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1322755549400620244961431044865771451838738981517861789120171951558630265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 264551109880124048992286208973154290367747796303572357824034390311726053 + (16000007814469125112208790687410354939357211703627664736288853243775 : Int) * 5) * (1322755549400620244961431044865771451838738981517861789120171951558630265 : Int) = (264631109919196394617847252926591342142444582362090496147715834577944928 : Int) * 5 * 264551109880124048992286208973154290367747796303572357824034390311726053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082F03LogY ^ 2) * q11EdgeS004G026082F03LogH3)) = N3.frac (264631109919196394617847252926591342142444582362090496147715834577944928) (1322755549400620244961431044865771451838738981517861789120171951558630265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1322755549400620244961431044865771451838738981517861789120171951558630265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1322755549400620244961431044865771451838738981517861789120171951558630265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (264631109919196394617847252926591342142444582362090496147715834577944928 : Int) * 1322755549400620244961431044865771451838738981517861789120171951558630265 = (264631109919196394617847252926591342142444582362090496147715834577944928 : Int) * 1322755549400620244961431044865771451838738981517861789120171951558630265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082F03LogY ^ 2) * q11EdgeS004G026082F03LogH3)) = q11EdgeS004G026082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F03LogY ^ 2) 2 3 q11EdgeS004G026082F03LogH3 q11EdgeS004G026082F03LogH2 q11EdgeS004G026082F03LogH3_exact hBridge32
theorem q11EdgeS004G026082F03LogH1_exact : hsum (q11EdgeS004G026082F03LogY ^ 2) 1 5 = q11EdgeS004G026082F03LogH1 := by
  have hBridge1 : q11EdgeS004G026082F03LogY = N3.frac (-5540881865) (269337025079) := rfl
  have hInt2 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5540881865 : Int) * (-5540881865 : Int) * (72542433078405874956241 : Int) = (30701371841885878225 : Int) * 269337025079 * 269337025079 := rfl
  have hBridge6 : (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) = N3.frac (30701371841885878225) (72542433078405874956241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F03LogY ^ 2) = (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) := pow_two q11EdgeS004G026082F03LogY
  have hBridge8 : (q11EdgeS004G026082F03LogY ^ 2) = N3.frac (30701371841885878225) (72542433078405874956241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F03LogH1 = N3.frac (6398685302386944743418407147373094060464719136594603929519995089868148204930508341888511094151) (19191181184296898096507418983797764112784451302080624584403121071442725910567432060110554646773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F03LogH2 = N3.frac (264631109919196394617847252926591342142444582362090496147715834577944928) (1322755549400620244961431044865771451838738981517861789120171951558630265) := rfl
  have hInt19 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1322755549400620244961431044865771451838738981517861789120171951558630265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19191181184296898096507418983797764112784451302080624584403121071442725910567432060110554646773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30701371841885878225 : Int) * (264631109919196394617847252926591342142444582362090496147715834577944928 : Int) * (19191181184296898096507418983797764112784451302080624584403121071442725910567432060110554646773 : Int) = (1624907621312044582600819440506022869902035901062401385621399387239568074697655184992878560 : Int) * 72542433078405874956241 * 1322755549400620244961431044865771451838738981517861789120171951558630265 := rfl
  have hBridge23 : ((q11EdgeS004G026082F03LogY ^ 2) * q11EdgeS004G026082F03LogH2) = N3.frac (1624907621312044582600819440506022869902035901062401385621399387239568074697655184992878560) (19191181184296898096507418983797764112784451302080624584403121071442725910567432060110554646773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19191181184296898096507418983797764112784451302080624584403121071442725910567432060110554646773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19191181184296898096507418983797764112784451302080624584403121071442725910567432060110554646773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19191181184296898096507418983797764112784451302080624584403121071442725910567432060110554646773 + (1624907621312044582600819440506022869902035901062401385621399387239568074697655184992878560 : Int) * 3) * (19191181184296898096507418983797764112784451302080624584403121071442725910567432060110554646773 : Int) = (6398685302386944743418407147373094060464719136594603929519995089868148204930508341888511094151 : Int) * 3 * 19191181184296898096507418983797764112784451302080624584403121071442725910567432060110554646773 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082F03LogY ^ 2) * q11EdgeS004G026082F03LogH2)) = N3.frac (6398685302386944743418407147373094060464719136594603929519995089868148204930508341888511094151) (19191181184296898096507418983797764112784451302080624584403121071442725910567432060110554646773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19191181184296898096507418983797764112784451302080624584403121071442725910567432060110554646773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19191181184296898096507418983797764112784451302080624584403121071442725910567432060110554646773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6398685302386944743418407147373094060464719136594603929519995089868148204930508341888511094151 : Int) * 19191181184296898096507418983797764112784451302080624584403121071442725910567432060110554646773 = (6398685302386944743418407147373094060464719136594603929519995089868148204930508341888511094151 : Int) * 19191181184296898096507418983797764112784451302080624584403121071442725910567432060110554646773 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082F03LogY ^ 2) * q11EdgeS004G026082F03LogH2)) = q11EdgeS004G026082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F03LogY ^ 2) 1 4 q11EdgeS004G026082F03LogH2 q11EdgeS004G026082F03LogH1 q11EdgeS004G026082F03LogH2_exact hBridge32
theorem q11EdgeS004G026082F03LogH0_exact : hsum (q11EdgeS004G026082F03LogY ^ 2) 0 6 = q11EdgeS004G026082F03LogH0 := by
  have hBridge1 : q11EdgeS004G026082F03LogY = N3.frac (-5540881865) (269337025079) := rfl
  have hInt2 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5540881865 : Int) * (-5540881865 : Int) * (72542433078405874956241 : Int) = (30701371841885878225 : Int) * 269337025079 * 269337025079 := rfl
  have hBridge6 : (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) = N3.frac (30701371841885878225) (72542433078405874956241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F03LogY ^ 2) = (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) := pow_two q11EdgeS004G026082F03LogY
  have hBridge8 : (q11EdgeS004G026082F03LogY ^ 2) = N3.frac (30701371841885878225) (72542433078405874956241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082F03LogH0 = N3.frac (1392371425174187526043674254224075960338741911086856962369180304961086364281264083957356189422115036504733200882622268) (1392174976757419734472264633233928054312676873017403700435402141874914166853210194640570897111869393006175230586860293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082F03LogH1 = N3.frac (6398685302386944743418407147373094060464719136594603929519995089868148204930508341888511094151) (19191181184296898096507418983797764112784451302080624584403121071442725910567432060110554646773) := rfl
  have hInt19 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19191181184296898096507418983797764112784451302080624584403121071442725910567432060110554646773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1392174976757419734472264633233928054312676873017403700435402141874914166853210194640570897111869393006175230586860293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30701371841885878225 : Int) * (6398685302386944743418407147373094060464719136594603929519995089868148204930508341888511094151 : Int) * (1392174976757419734472264633233928054312676873017403700435402141874914166853210194640570897111869393006175230586860293 : Int) = (196448416767791571409620990147906026065038069453261933778163086172197428053889316785292310245643498557970295761975 : Int) * 72542433078405874956241 * 19191181184296898096507418983797764112784451302080624584403121071442725910567432060110554646773 := rfl
  have hBridge23 : ((q11EdgeS004G026082F03LogY ^ 2) * q11EdgeS004G026082F03LogH1) = N3.frac (196448416767791571409620990147906026065038069453261933778163086172197428053889316785292310245643498557970295761975) (1392174976757419734472264633233928054312676873017403700435402141874914166853210194640570897111869393006175230586860293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1392174976757419734472264633233928054312676873017403700435402141874914166853210194640570897111869393006175230586860293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1392174976757419734472264633233928054312676873017403700435402141874914166853210194640570897111869393006175230586860293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1392174976757419734472264633233928054312676873017403700435402141874914166853210194640570897111869393006175230586860293 + (196448416767791571409620990147906026065038069453261933778163086172197428053889316785292310245643498557970295761975 : Int) * 1) * (1392174976757419734472264633233928054312676873017403700435402141874914166853210194640570897111869393006175230586860293 : Int) = (1392371425174187526043674254224075960338741911086856962369180304961086364281264083957356189422115036504733200882622268 : Int) * 1 * 1392174976757419734472264633233928054312676873017403700435402141874914166853210194640570897111869393006175230586860293 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082F03LogY ^ 2) * q11EdgeS004G026082F03LogH1)) = N3.frac (1392371425174187526043674254224075960338741911086856962369180304961086364281264083957356189422115036504733200882622268) (1392174976757419734472264633233928054312676873017403700435402141874914166853210194640570897111869393006175230586860293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1392174976757419734472264633233928054312676873017403700435402141874914166853210194640570897111869393006175230586860293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1392174976757419734472264633233928054312676873017403700435402141874914166853210194640570897111869393006175230586860293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1392371425174187526043674254224075960338741911086856962369180304961086364281264083957356189422115036504733200882622268 : Int) * 1392174976757419734472264633233928054312676873017403700435402141874914166853210194640570897111869393006175230586860293 = (1392371425174187526043674254224075960338741911086856962369180304961086364281264083957356189422115036504733200882622268 : Int) * 1392174976757419734472264633233928054312676873017403700435402141874914166853210194640570897111869393006175230586860293 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082F03LogY ^ 2) * q11EdgeS004G026082F03LogH1)) = q11EdgeS004G026082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082F03LogY ^ 2) 0 5 q11EdgeS004G026082F03LogH1 q11EdgeS004G026082F03LogH0 q11EdgeS004G026082F03LogH1_exact hBridge32
theorem q11EdgeS004G026082F03LogP0_exact : (q11EdgeS004G026082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G026082F03LogP0 := by
  have hBridge1 : q11EdgeS004G026082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G026082F03LogP1_exact : (q11EdgeS004G026082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G026082F03LogP1 := by
  have hBridge1 : q11EdgeS004G026082F03LogP1 = N3.frac (30701371841885878225) (72542433078405874956241) := rfl
  have hBridge2 : q11EdgeS004G026082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082F03LogY = N3.frac (-5540881865) (269337025079) := rfl
  have hInt4 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5540881865 : Int) * (-5540881865 : Int) * (72542433078405874956241 : Int) = (30701371841885878225 : Int) * 269337025079 * 269337025079 := rfl
  have hBridge8 : (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) = N3.frac (30701371841885878225) (72542433078405874956241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F03LogY ^ 2) = (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) := pow_two q11EdgeS004G026082F03LogY
  have hBridge10 : (q11EdgeS004G026082F03LogY ^ 2) = N3.frac (30701371841885878225) (72542433078405874956241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30701371841885878225 : Int) * (72542433078405874956241 : Int) = (30701371841885878225 : Int) * 1 * 72542433078405874956241 := rfl
  have hBridge15 : (q11EdgeS004G026082F03LogP0 * (q11EdgeS004G026082F03LogY ^ 2)) = N3.frac (30701371841885878225) (72542433078405874956241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30701371841885878225 : Int) * 72542433078405874956241 = (30701371841885878225 : Int) * 72542433078405874956241 := rfl
  have hBridge19 : (q11EdgeS004G026082F03LogP0 * (q11EdgeS004G026082F03LogY ^ 2)) = q11EdgeS004G026082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F03LogY ^ 2) 0 q11EdgeS004G026082F03LogP0 q11EdgeS004G026082F03LogP1 q11EdgeS004G026082F03LogP0_exact hBridge19
theorem q11EdgeS004G026082F03LogP2_exact : (q11EdgeS004G026082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G026082F03LogP2 := by
  have hBridge1 : q11EdgeS004G026082F03LogP2 = N3.frac (942574232973743082864924904679529150625) (5262404596934994867786462576359699633664850081) := rfl
  have hBridge2 : q11EdgeS004G026082F03LogP1 = N3.frac (30701371841885878225) (72542433078405874956241) := rfl
  have hBridge3 : q11EdgeS004G026082F03LogY = N3.frac (-5540881865) (269337025079) := rfl
  have hInt4 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5540881865 : Int) * (-5540881865 : Int) * (72542433078405874956241 : Int) = (30701371841885878225 : Int) * 269337025079 * 269337025079 := rfl
  have hBridge8 : (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) = N3.frac (30701371841885878225) (72542433078405874956241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F03LogY ^ 2) = (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) := pow_two q11EdgeS004G026082F03LogY
  have hBridge10 : (q11EdgeS004G026082F03LogY ^ 2) = N3.frac (30701371841885878225) (72542433078405874956241) := hBridge9.trans hBridge8
  have hInt11 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5262404596934994867786462576359699633664850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30701371841885878225 : Int) * (30701371841885878225 : Int) * (5262404596934994867786462576359699633664850081 : Int) = (942574232973743082864924904679529150625 : Int) * 72542433078405874956241 * 72542433078405874956241 := rfl
  have hBridge15 : (q11EdgeS004G026082F03LogP1 * (q11EdgeS004G026082F03LogY ^ 2)) = N3.frac (942574232973743082864924904679529150625) (5262404596934994867786462576359699633664850081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5262404596934994867786462576359699633664850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5262404596934994867786462576359699633664850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (942574232973743082864924904679529150625 : Int) * 5262404596934994867786462576359699633664850081 = (942574232973743082864924904679529150625 : Int) * 5262404596934994867786462576359699633664850081 := rfl
  have hBridge19 : (q11EdgeS004G026082F03LogP1 * (q11EdgeS004G026082F03LogY ^ 2)) = q11EdgeS004G026082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F03LogY ^ 2) 1 q11EdgeS004G026082F03LogP1 q11EdgeS004G026082F03LogP2 q11EdgeS004G026082F03LogP1_exact hBridge19
theorem q11EdgeS004G026082F03LogP3_exact : (q11EdgeS004G026082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G026082F03LogP3 := by
  have hBridge1 : q11EdgeS004G026082F03LogP3 = N3.frac (28938322015107255565075251068962112983452818028416432640625) (381747633304652307348176347724609365610025680091735004075085700305521) := rfl
  have hBridge2 : q11EdgeS004G026082F03LogP2 = N3.frac (942574232973743082864924904679529150625) (5262404596934994867786462576359699633664850081) := rfl
  have hBridge3 : q11EdgeS004G026082F03LogY = N3.frac (-5540881865) (269337025079) := rfl
  have hInt4 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5540881865 : Int) * (-5540881865 : Int) * (72542433078405874956241 : Int) = (30701371841885878225 : Int) * 269337025079 * 269337025079 := rfl
  have hBridge8 : (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) = N3.frac (30701371841885878225) (72542433078405874956241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F03LogY ^ 2) = (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) := pow_two q11EdgeS004G026082F03LogY
  have hBridge10 : (q11EdgeS004G026082F03LogY ^ 2) = N3.frac (30701371841885878225) (72542433078405874956241) := hBridge9.trans hBridge8
  have hInt11 : (5262404596934994867786462576359699633664850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (381747633304652307348176347724609365610025680091735004075085700305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (942574232973743082864924904679529150625 : Int) * (30701371841885878225 : Int) * (381747633304652307348176347724609365610025680091735004075085700305521 : Int) = (28938322015107255565075251068962112983452818028416432640625 : Int) * 5262404596934994867786462576359699633664850081 * 72542433078405874956241 := rfl
  have hBridge15 : (q11EdgeS004G026082F03LogP2 * (q11EdgeS004G026082F03LogY ^ 2)) = N3.frac (28938322015107255565075251068962112983452818028416432640625) (381747633304652307348176347724609365610025680091735004075085700305521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (381747633304652307348176347724609365610025680091735004075085700305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (381747633304652307348176347724609365610025680091735004075085700305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28938322015107255565075251068962112983452818028416432640625 : Int) * 381747633304652307348176347724609365610025680091735004075085700305521 = (28938322015107255565075251068962112983452818028416432640625 : Int) * 381747633304652307348176347724609365610025680091735004075085700305521 := rfl
  have hBridge19 : (q11EdgeS004G026082F03LogP2 * (q11EdgeS004G026082F03LogY ^ 2)) = q11EdgeS004G026082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F03LogY ^ 2) 2 q11EdgeS004G026082F03LogP2 q11EdgeS004G026082F03LogP3 q11EdgeS004G026082F03LogP2_exact hBridge19
theorem q11EdgeS004G026082F03LogP4_exact : (q11EdgeS004G026082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G026082F03LogP4 := by
  have hBridge1 : q11EdgeS004G026082F03LogP4 = N3.frac (888446184666040101941613494959248800054440355611752039700819196549133937890625) (27692902141842565795826001419621593236341199570101911377205080911172764661713466176205706561) := rfl
  have hBridge2 : q11EdgeS004G026082F03LogP3 = N3.frac (28938322015107255565075251068962112983452818028416432640625) (381747633304652307348176347724609365610025680091735004075085700305521) := rfl
  have hBridge3 : q11EdgeS004G026082F03LogY = N3.frac (-5540881865) (269337025079) := rfl
  have hInt4 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5540881865 : Int) * (-5540881865 : Int) * (72542433078405874956241 : Int) = (30701371841885878225 : Int) * 269337025079 * 269337025079 := rfl
  have hBridge8 : (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) = N3.frac (30701371841885878225) (72542433078405874956241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F03LogY ^ 2) = (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) := pow_two q11EdgeS004G026082F03LogY
  have hBridge10 : (q11EdgeS004G026082F03LogY ^ 2) = N3.frac (30701371841885878225) (72542433078405874956241) := hBridge9.trans hBridge8
  have hInt11 : (381747633304652307348176347724609365610025680091735004075085700305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27692902141842565795826001419621593236341199570101911377205080911172764661713466176205706561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28938322015107255565075251068962112983452818028416432640625 : Int) * (30701371841885878225 : Int) * (27692902141842565795826001419621593236341199570101911377205080911172764661713466176205706561 : Int) = (888446184666040101941613494959248800054440355611752039700819196549133937890625 : Int) * 381747633304652307348176347724609365610025680091735004075085700305521 * 72542433078405874956241 := rfl
  have hBridge15 : (q11EdgeS004G026082F03LogP3 * (q11EdgeS004G026082F03LogY ^ 2)) = N3.frac (888446184666040101941613494959248800054440355611752039700819196549133937890625) (27692902141842565795826001419621593236341199570101911377205080911172764661713466176205706561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27692902141842565795826001419621593236341199570101911377205080911172764661713466176205706561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27692902141842565795826001419621593236341199570101911377205080911172764661713466176205706561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (888446184666040101941613494959248800054440355611752039700819196549133937890625 : Int) * 27692902141842565795826001419621593236341199570101911377205080911172764661713466176205706561 = (888446184666040101941613494959248800054440355611752039700819196549133937890625 : Int) * 27692902141842565795826001419621593236341199570101911377205080911172764661713466176205706561 := rfl
  have hBridge19 : (q11EdgeS004G026082F03LogP3 * (q11EdgeS004G026082F03LogY ^ 2)) = q11EdgeS004G026082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F03LogY ^ 2) 3 q11EdgeS004G026082F03LogP3 q11EdgeS004G026082F03LogP4 q11EdgeS004G026082F03LogP3_exact hBridge19
theorem q11EdgeS004G026082F03LogP5_exact : (q11EdgeS004G026082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G026082F03LogP5 := by
  have hBridge1 : q11EdgeS004G026082F03LogP5 = N3.frac (27276516676936904703806995803534332169054980175118277925942752231636116294577550211076432119140625) (2008910500371457048300526166282724465097657825421938961667246957972459115228297539163882968415395949503860361597201) := rfl
  have hBridge2 : q11EdgeS004G026082F03LogP4 = N3.frac (888446184666040101941613494959248800054440355611752039700819196549133937890625) (27692902141842565795826001419621593236341199570101911377205080911172764661713466176205706561) := rfl
  have hBridge3 : q11EdgeS004G026082F03LogY = N3.frac (-5540881865) (269337025079) := rfl
  have hInt4 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5540881865 : Int) * (-5540881865 : Int) * (72542433078405874956241 : Int) = (30701371841885878225 : Int) * 269337025079 * 269337025079 := rfl
  have hBridge8 : (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) = N3.frac (30701371841885878225) (72542433078405874956241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F03LogY ^ 2) = (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) := pow_two q11EdgeS004G026082F03LogY
  have hBridge10 : (q11EdgeS004G026082F03LogY ^ 2) = N3.frac (30701371841885878225) (72542433078405874956241) := hBridge9.trans hBridge8
  have hInt11 : (27692902141842565795826001419621593236341199570101911377205080911172764661713466176205706561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2008910500371457048300526166282724465097657825421938961667246957972459115228297539163882968415395949503860361597201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (888446184666040101941613494959248800054440355611752039700819196549133937890625 : Int) * (30701371841885878225 : Int) * (2008910500371457048300526166282724465097657825421938961667246957972459115228297539163882968415395949503860361597201 : Int) = (27276516676936904703806995803534332169054980175118277925942752231636116294577550211076432119140625 : Int) * 27692902141842565795826001419621593236341199570101911377205080911172764661713466176205706561 * 72542433078405874956241 := rfl
  have hBridge15 : (q11EdgeS004G026082F03LogP4 * (q11EdgeS004G026082F03LogY ^ 2)) = N3.frac (27276516676936904703806995803534332169054980175118277925942752231636116294577550211076432119140625) (2008910500371457048300526166282724465097657825421938961667246957972459115228297539163882968415395949503860361597201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2008910500371457048300526166282724465097657825421938961667246957972459115228297539163882968415395949503860361597201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2008910500371457048300526166282724465097657825421938961667246957972459115228297539163882968415395949503860361597201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27276516676936904703806995803534332169054980175118277925942752231636116294577550211076432119140625 : Int) * 2008910500371457048300526166282724465097657825421938961667246957972459115228297539163882968415395949503860361597201 = (27276516676936904703806995803534332169054980175118277925942752231636116294577550211076432119140625 : Int) * 2008910500371457048300526166282724465097657825421938961667246957972459115228297539163882968415395949503860361597201 := rfl
  have hBridge19 : (q11EdgeS004G026082F03LogP4 * (q11EdgeS004G026082F03LogY ^ 2)) = q11EdgeS004G026082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F03LogY ^ 2) 4 q11EdgeS004G026082F03LogP4 q11EdgeS004G026082F03LogP5 q11EdgeS004G026082F03LogP4_exact hBridge19
theorem q11EdgeS004G026082F03LogP6_exact : (q11EdgeS004G026082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G026082F03LogP6 := by
  have hBridge1 : q11EdgeS004G026082F03LogP6 = N3.frac (837426481050041252385108310037436806116782462837672372524894665956483816963521052590039516667168706519177910400390625) (145731255533703283529122683593476826618017465817119786241431790446644260769009877136144511151330917355289301599937402704538516392743081441) := rfl
  have hBridge2 : q11EdgeS004G026082F03LogP5 = N3.frac (27276516676936904703806995803534332169054980175118277925942752231636116294577550211076432119140625) (2008910500371457048300526166282724465097657825421938961667246957972459115228297539163882968415395949503860361597201) := rfl
  have hBridge3 : q11EdgeS004G026082F03LogY = N3.frac (-5540881865) (269337025079) := rfl
  have hInt4 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5540881865 : Int) * (-5540881865 : Int) * (72542433078405874956241 : Int) = (30701371841885878225 : Int) * 269337025079 * 269337025079 := rfl
  have hBridge8 : (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) = N3.frac (30701371841885878225) (72542433078405874956241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F03LogY ^ 2) = (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) := pow_two q11EdgeS004G026082F03LogY
  have hBridge10 : (q11EdgeS004G026082F03LogY ^ 2) = N3.frac (30701371841885878225) (72542433078405874956241) := hBridge9.trans hBridge8
  have hInt11 : (2008910500371457048300526166282724465097657825421938961667246957972459115228297539163882968415395949503860361597201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145731255533703283529122683593476826618017465817119786241431790446644260769009877136144511151330917355289301599937402704538516392743081441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27276516676936904703806995803534332169054980175118277925942752231636116294577550211076432119140625 : Int) * (30701371841885878225 : Int) * (145731255533703283529122683593476826618017465817119786241431790446644260769009877136144511151330917355289301599937402704538516392743081441 : Int) = (837426481050041252385108310037436806116782462837672372524894665956483816963521052590039516667168706519177910400390625 : Int) * 2008910500371457048300526166282724465097657825421938961667246957972459115228297539163882968415395949503860361597201 * 72542433078405874956241 := rfl
  have hBridge15 : (q11EdgeS004G026082F03LogP5 * (q11EdgeS004G026082F03LogY ^ 2)) = N3.frac (837426481050041252385108310037436806116782462837672372524894665956483816963521052590039516667168706519177910400390625) (145731255533703283529122683593476826618017465817119786241431790446644260769009877136144511151330917355289301599937402704538516392743081441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145731255533703283529122683593476826618017465817119786241431790446644260769009877136144511151330917355289301599937402704538516392743081441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145731255533703283529122683593476826618017465817119786241431790446644260769009877136144511151330917355289301599937402704538516392743081441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (837426481050041252385108310037436806116782462837672372524894665956483816963521052590039516667168706519177910400390625 : Int) * 145731255533703283529122683593476826618017465817119786241431790446644260769009877136144511151330917355289301599937402704538516392743081441 = (837426481050041252385108310037436806116782462837672372524894665956483816963521052590039516667168706519177910400390625 : Int) * 145731255533703283529122683593476826618017465817119786241431790446644260769009877136144511151330917355289301599937402704538516392743081441 := rfl
  have hBridge19 : (q11EdgeS004G026082F03LogP5 * (q11EdgeS004G026082F03LogY ^ 2)) = q11EdgeS004G026082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F03LogY ^ 2) 5 q11EdgeS004G026082F03LogP5 q11EdgeS004G026082F03LogP6 q11EdgeS004G026082F03LogP5_exact hBridge19
def q11EdgeS004G026082F03LogPositive : QI := ⟨((3765371575947 : Rat) / 1099511627776), ((3765371575949 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G026082F03LogPositive_exact : logPos q11EdgeS004G026082F03LogArgument q11EdgeS004G026082F03LogK = q11EdgeS004G026082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G026082F03LogArgument q11EdgeS004G026082F03LogK q11EdgeS004G026082F03LogDown q11EdgeS004G026082F03LogUp q11EdgeS004G026082F03LogY q11EdgeS004G026082F03LogH0 q11EdgeS004G026082F03LogP6 q11EdgeS004G026082F03LogPositive
    q11EdgeS004G026082F03LogDown_exact q11EdgeS004G026082F03LogUp_exact q11EdgeS004G026082F03LogY_exact q11EdgeS004G026082F03LogH0_exact q11EdgeS004G026082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F03LogDown = N3.frac (131898071607) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G026082F03LogUp = N3.frac (1055184572857) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G026082F03LogY = N3.frac (-5540881865) (269337025079) := rfl
  have hBridge7 : q11EdgeS004G026082F03LogH0 = N3.frac (1392371425174187526043674254224075960338741911086856962369180304961086364281264083957356189422115036504733200882622268) (1392174976757419734472264633233928054312676873017403700435402141874914166853210194640570897111869393006175230586860293) := rfl
  have hBridge8 : q11EdgeS004G026082F03LogP6 = N3.frac (837426481050041252385108310037436806116782462837672372524894665956483816963521052590039516667168706519177910400390625) (145731255533703283529122683593476826618017465817119786241431790446644260769009877136144511151330917355289301599937402704538516392743081441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (131898071607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131898071606 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G026082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (269337025079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269337025078 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-5540881865 : Int) * 1 < (0 : Int) * 269337025079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5540881864 rfl
  have hBridge16 : q11EdgeS004G026082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G026082F03LogY) = N3.frac (5540881865) (269337025079) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-5540881865) (269337025079))
  have hInt18 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1392174976757419734472264633233928054312676873017403700435402141874914166853210194640570897111869393006175230586860293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (374964266629269401122885860351251217238095125055511758867637309905614073038715464705565915106297095372676725282441798623610288147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-5540881865 : Int) * (1392371425174187526043674254224075960338741911086856962369180304961086364281264083957356189422115036504733200882622268 : Int) * (374964266629269401122885860351251217238095125055511758867637309905614073038715464705565915106297095372676725282441798623610288147 : Int) = (-7714965579091860129164609873197582135023394312056608182640378586674052966544839922075152343314502035712889179433923718406369820 : Int) * 269337025079 * 1392174976757419734472264633233928054312676873017403700435402141874914166853210194640570897111869393006175230586860293 := rfl
  have hBridge22 : (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogH0) = N3.frac (-7714965579091860129164609873197582135023394312056608182640378586674052966544839922075152343314502035712889179433923718406369820) (374964266629269401122885860351251217238095125055511758867637309905614073038715464705565915106297095372676725282441798623610288147) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (374964266629269401122885860351251217238095125055511758867637309905614073038715464705565915106297095372676725282441798623610288147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (374964266629269401122885860351251217238095125055511758867637309905614073038715464705565915106297095372676725282441798623610288147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7714965579091860129164609873197582135023394312056608182640378586674052966544839922075152343314502035712889179433923718406369820 : Int) * (374964266629269401122885860351251217238095125055511758867637309905614073038715464705565915106297095372676725282441798623610288147 : Int) = (-15429931158183720258329219746395164270046788624113216365280757173348105933089679844150304686629004071425778358867847436812739640 : Int) * 1 * 374964266629269401122885860351251217238095125055511758867637309905614073038715464705565915106297095372676725282441798623610288147 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogH0)) = N3.frac (-15429931158183720258329219746395164270046788624113216365280757173348105933089679844150304686629004071425778358867847436812739640) (374964266629269401122885860351251217238095125055511758867637309905614073038715464705565915106297095372676725282441798623610288147) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (145731255533703283529122683593476826618017465817119786241431790446644260769009877136144511151330917355289301599937402704538516392743081441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39250822826475198805627963857884049891622304944045617094455633292395697874134229104216462897334210451949630978322735057062412816793695939678356458839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5540881865 : Int) * (837426481050041252385108310037436806116782462837672372524894665956483816963521052590039516667168706519177910400390625 : Int) * (39250822826475198805627963857884049891622304944045617094455633292395697874134229104216462897334210451949630978322735057062412816793695939678356458839 : Int) = (4640081202120939732842534631147231070096001020487295287734713115633514060579153166841861237534480326847620158446119302978515625 : Int) * 269337025079 * 145731255533703283529122683593476826618017465817119786241431790446644260769009877136144511151330917355289301599937402704538516392743081441 := rfl
  have hBridge32 : ((-q11EdgeS004G026082F03LogY) * q11EdgeS004G026082F03LogP6) = N3.frac (4640081202120939732842534631147231070096001020487295287734713115633514060579153166841861237534480326847620158446119302978515625) (39250822826475198805627963857884049891622304944045617094455633292395697874134229104216462897334210451949630978322735057062412816793695939678356458839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (269337025079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-5540881865 : Int) * (-5540881865 : Int) * (72542433078405874956241 : Int) = (30701371841885878225 : Int) * 269337025079 * 269337025079 := rfl
  have hBridge37 : (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) = N3.frac (30701371841885878225) (72542433078405874956241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G026082F03LogY ^ 2) = (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogY) := pow_two q11EdgeS004G026082F03LogY
  have hBridge39 : (q11EdgeS004G026082F03LogY ^ 2) = N3.frac (30701371841885878225) (72542433078405874956241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 72542433078405874956241 - (30701371841885878225 : Int) * 1) * (72542433078405874956241 : Int) = (72511731706563989078016 : Int) * 1 * 72542433078405874956241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G026082F03LogY ^ 2)) = N3.frac (72511731706563989078016) (72542433078405874956241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (39250822826475198805627963857884049891622304944045617094455633292395697874134229104216462897334210451949630978322735057062412816793695939678356458839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (72542433078405874956241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (39234211113088178256916568380764629231271834248851223681198333736932567281320596930214325453821703550007135082548487071522908742302347176050964824064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (72511731706563989078016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4640081202120939732842534631147231070096001020487295287734713115633514060579153166841861237534480326847620158446119302978515625 : Int) * 72542433078405874956241 * (39234211113088178256916568380764629231271834248851223681198333736932567281320596930214325453821703550007135082548487071522908742302347176050964824064 : Int) = (4640081202120939732842534631147231070096001020487295287734713115633514060579153166841861237534480326847620158446119302978515625 : Int) * 39250822826475198805627963857884049891622304944045617094455633292395697874134229104216462897334210451949630978322735057062412816793695939678356458839 * (72511731706563989078016 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G026082F03LogY) * q11EdgeS004G026082F03LogP6) / ((1 : Rat) - (q11EdgeS004G026082F03LogY ^ 2))) = N3.frac (4640081202120939732842534631147231070096001020487295287734713115633514060579153166841861237534480326847620158446119302978515625) (39234211113088178256916568380764629231271834248851223681198333736932567281320596930214325453821703550007135082548487071522908742302347176050964824064) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (39234211113088178256916568380764629231271834248851223681198333736932567281320596930214325453821703550007135082548487071522908742302347176050964824064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (19617105556544089128458284190382314615635917124425611840599166868466283640660298465107162726910851775003567541274243535761454371151173588025482412032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4640081202120939732842534631147231070096001020487295287734713115633514060579153166841861237534480326847620158446119302978515625 : Int) * (19617105556544089128458284190382314615635917124425611840599166868466283640660298465107162726910851775003567541274243535761454371151173588025482412032 : Int) = (4640081202120939732842534631147231070096001020487295287734713115633514060579153166841861237534480326847620158446119302978515625 : Int) * 1 * 39234211113088178256916568380764629231271834248851223681198333736932567281320596930214325453821703550007135082548487071522908742302347176050964824064 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G026082F03LogY) * q11EdgeS004G026082F03LogP6) / ((1 : Rat) - (q11EdgeS004G026082F03LogY ^ 2)))) = N3.frac (4640081202120939732842534631147231070096001020487295287734713115633514060579153166841861237534480326847620158446119302978515625) (19617105556544089128458284190382314615635917124425611840599166868466283640660298465107162726910851775003567541274243535761454371151173588025482412032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G026082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G026082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G026082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G026082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1055184572857 : Int) * 137438953472 - (131898071607 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS004G026082F03LogUp - q11EdgeS004G026082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1055184572856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (131898071607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (1055184572856 : Int) = (1 : Int) * 1099511627776 * (131898071607 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G026082F03LogUp - q11EdgeS004G026082F03LogDown) / q11EdgeS004G026082F03LogDown) = N3.frac (1) (1055184572856) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (374964266629269401122885860351251217238095125055511758867637309905614073038715464705565915106297095372676725282441798623610288147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19617105556544089128458284190382314615635917124425611840599166868466283640660298465107162726910851775003567541274243535761454371151173588025482412032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4531551383561684588673863647978314676211896855742316335178407546615711520992528945439754589916406760025824102034350256760895959735921098833886437179392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15429931158183720258329219746395164270046788624113216365280757173348105933089679844150304686629004071425778358867847436812739640 : Int) * 19617105556544089128458284190382314615635917124425611840599166868466283640660298465107162726910851775003567541274243535761454371151173588025482412032 - (4640081202120939732842534631147231070096001020487295287734713115633514060579153166841861237534480326847620158446119302978515625 : Int) * 374964266629269401122885860351251217238095125055511758867637309905614073038715464705565915106297095372676725282441798623610288147) * (4531551383561684588673863647978314676211896855742316335178407546615711520992528945439754589916406760025824102034350256760895959735921098833886437179392 : Int) = (-186475171398828347047185155676449848777418648635604173912069177502700533223908156904625664230751067330931316122492810654684834821931985506855813068415 : Int) * 374964266629269401122885860351251217238095125055511758867637309905614073038715464705565915106297095372676725282441798623610288147 * 19617105556544089128458284190382314615635917124425611840599166868466283640660298465107162726910851775003567541274243535761454371151173588025482412032 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082F03LogY) * q11EdgeS004G026082F03LogP6) / ((1 : Rat) - (q11EdgeS004G026082F03LogY ^ 2))))) = N3.frac (-186475171398828347047185155676449848777418648635604173912069177502700533223908156904625664230751067330931316122492810654684834821931985506855813068415) (4531551383561684588673863647978314676211896855742316335178407546615711520992528945439754589916406760025824102034350256760895959735921098833886437179392) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G026082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4531551383561684588673863647978314676211896855742316335178407546615711520992528945439754589916406760025824102034350256760895959735921098833886437179392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (432162416797798594348322262571174113866033254217368730085221056615420486544850248855567416183129001619894418910441423107232662175743207820309299200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-186475171398828347047185155676449848777418648635604173912069177502700533223908156904625664230751067330931316122492810654684834821931985506855813068415 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 4531551383561684588673863647978314676211896855742316335178407546615711520992528945439754589916406760025824102034350256760895959735921098833886437179392) * (432162416797798594348322262571174113866033254217368730085221056615420486544850248855567416183129001619894418910441423107232662175743207820309299200000000000000000000 : Int) = (1479977145575778627818485937440938235893960683898542067508485262798607718187219165341752973721530753594369302599017202949139802686926909264714252020596932347113793457 : Int) * 4531551383561684588673863647978314676211896855742316335178407546615711520992528945439754589916406760025824102034350256760895959735921098833886437179392 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082F03LogY) * q11EdgeS004G026082F03LogP6) / ((1 : Rat) - (q11EdgeS004G026082F03LogY ^ 2))))) + ((q11EdgeS004G026082F03LogK : Rat) * L2.lo)) = N3.frac (1479977145575778627818485937440938235893960683898542067508485262798607718187219165341752973721530753594369302599017202949139802686926909264714252020596932347113793457) (432162416797798594348322262571174113866033254217368730085221056615420486544850248855567416183129001619894418910441423107232662175743207820309299200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (374964266629269401122885860351251217238095125055511758867637309905614073038715464705565915106297095372676725282441798623610288147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19617105556544089128458284190382314615635917124425611840599166868466283640660298465107162726910851775003567541274243535761454371151173588025482412032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4531551383561684588673863647978314676211896855742316335178407546615711520992528945439754589916406760025824102034350256760895959735921098833886437179392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15429931158183720258329219746395164270046788624113216365280757173348105933089679844150304686629004071425778358867847436812739640 : Int) * 19617105556544089128458284190382314615635917124425611840599166868466283640660298465107162726910851775003567541274243535761454371151173588025482412032 + (4640081202120939732842534631147231070096001020487295287734713115633514060579153166841861237534480326847620158446119302978515625 : Int) * 374964266629269401122885860351251217238095125055511758867637309905614073038715464705565915106297095372676725282441798623610288147) * (4531551383561684588673863647978314676211896855742316335178407546615711520992528945439754589916406760025824102034350256760895959735921098833886437179392 : Int) = (-186475171398828347045041438161069974620845397636014153157684825031235402800974719445202980734763498567850376230751880743681234308729878388879738849665 : Int) * 374964266629269401122885860351251217238095125055511758867637309905614073038715464705565915106297095372676725282441798623610288147 * 19617105556544089128458284190382314615635917124425611840599166868466283640660298465107162726910851775003567541274243535761454371151173588025482412032 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082F03LogY) * q11EdgeS004G026082F03LogP6) / ((1 : Rat) - (q11EdgeS004G026082F03LogY ^ 2))))) = N3.frac (-186475171398828347045041438161069974620845397636014153157684825031235402800974719445202980734763498567850376230751880743681234308729878388879738849665) (4531551383561684588673863647978314676211896855742316335178407546615711520992528945439754589916406760025824102034350256760895959735921098833886437179392) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4531551383561684588673863647978314676211896855742316335178407546615711520992528945439754589916406760025824102034350256760895959735921098833886437179392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1055184572856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4531551383561684588673863647978314676211896855742316335178407546615711520992528945439754589916406760025824102034350256760895959735921098833886437179392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-186475171398828347045041438161069974620845397636014153157684825031235402800974719445202980734763498567850376230751880743681234308729878388879738849665 : Int) * 1055184572856 + (1 : Int) * 4531551383561684588673863647978314676211896855742316335178407546615711520992528945439754589916406760025824102034350256760895959735921098833886437179392) * (4531551383561684588673863647978314676211896855742316335178407546615711520992528945439754589916406760025824102034350256760895959735921098833886437179392 : Int) = (-186475171394533789012131208203213173427913538834099993137816949860888895497417308003873278700737237569040087195324042164831997273765014386105068341633 : Int) * 4531551383561684588673863647978314676211896855742316335178407546615711520992528945439754589916406760025824102034350256760895959735921098833886437179392 * 1055184572856 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082F03LogY) * q11EdgeS004G026082F03LogP6) / ((1 : Rat) - (q11EdgeS004G026082F03LogY ^ 2))))) + ((q11EdgeS004G026082F03LogUp - q11EdgeS004G026082F03LogDown) / q11EdgeS004G026082F03LogDown)) = N3.frac (-186475171394533789012131208203213173427913538834099993137816949860888895497417308003873278700737237569040087195324042164831997273765014386105068341633) (4531551383561684588673863647978314676211896855742316335178407546615711520992528945439754589916406760025824102034350256760895959735921098833886437179392) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G026082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4531551383561684588673863647978314676211896855742316335178407546615711520992528945439754589916406760025824102034350256760895959735921098833886437179392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (432162416797798594348322262571174113866033254217368730085221056615420486544850248855567416183129001619894418910441423107232662175743207820309299200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-186475171394533789012131208203213173427913538834099993137816949860888895497417308003873278700737237569040087195324042164831997273765014386105068341633 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 4531551383561684588673863647978314676211896855742316335178407546615711520992528945439754589916406760025824102034350256760895959735921098833886437179392) * (432162416797798594348322262571174113866033254217368730085221056615420486544850248855567416183129001619894418910441423107232662175743207820309299200000000000000000000 : Int) = (1479977145576188188790481453683065186948807869800317022700604070774426659246558963948037205206418494157675157575361388043017781780320113229382070521636590463852058703 : Int) * 4531551383561684588673863647978314676211896855742316335178407546615711520992528945439754589916406760025824102034350256760895959735921098833886437179392 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082F03LogY) * q11EdgeS004G026082F03LogP6) / ((1 : Rat) - (q11EdgeS004G026082F03LogY ^ 2))))) + ((q11EdgeS004G026082F03LogUp - q11EdgeS004G026082F03LogDown) / q11EdgeS004G026082F03LogDown)) + ((q11EdgeS004G026082F03LogK : Rat) * L2.hi)) = N3.frac (1479977145576188188790481453683065186948807869800317022700604070774426659246558963948037205206418494157675157575361388043017781780320113229382070521636590463852058703) (432162416797798594348322262571174113866033254217368730085221056615420486544850248855567416183129001619894418910441423107232662175743207820309299200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (432162416797798594348322262571174113866033254217368730085221056615420486544850248855567416183129001619894418910441423107232662175743207820309299200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3765371575947 : Int) * 432162416797798594348322262571174113866033254217368730085221056615420486544850248855567416183129001619894418910441423107232662175743207820309299200000000000000000000 ≤ (1479977145575778627818485937440938235893960683898542067508485262798607718187219165341752973721530753594369302599017202949139802686926909264714252020596932347113793457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 311317389691583666404698226569722815069602978880230429929962167054133973371880415477551039886390728172692253725181440624004214443461796989683821767235299408328261632 rfl
  have hInt115 : (1479977145575778627818485937440938235893960683898542067508485262798607718187219165341752973721530753594369302599017202949139802686926909264714252020596932347113793457 : Int) * 1099511627776 < ((3765371575947 : Int)+1) * 432162416797798594348322262571174113866033254217368730085221056615420486544850248855567416183129001619894418910441423107232662175743207820309299200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120845027106214927943624036001451298796430275337138300155258889561286513172969833378016376296738273447202165185259982483228447732281410830625477432764700591671738367 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082F03LogY) * q11EdgeS004G026082F03LogP6) / ((1 : Rat) - (q11EdgeS004G026082F03LogY ^ 2))))) + ((q11EdgeS004G026082F03LogK : Rat) * L2.lo))) = N3.frac (3765371575947) 1099511627776 := root129_rdn_cert (3765371575947 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (432162416797798594348322262571174113866033254217368730085221056615420486544850248855567416183129001619894418910441423107232662175743207820309299200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3765371575949 : Int)-1) * 432162416797798594348322262571174113866033254217368730085221056615420486544850248855567416183129001619894418910441423107232662175743207820309299200000000000000000000 < (1479977145576188188790481453683065186948807869800317022700604070774426659246558963948037205206418494157675157575361388043017781780320113229382070521636590463852058703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 329472023886095886410826462753458326997029155578875063722196641246017260322621669492092795090465507344382761016752182814829970675608500370417366832655951784237334527 rfl
  have hInt119 : (1479977145576188188790481453683065186948807869800317022700604070774426659246558963948037205206418494157675157575361388043017781780320113229382070521636590463852058703 : Int) * 1099511627776 ≤ (3765371575949 : Int) * 432162416797798594348322262571174113866033254217368730085221056615420486544850248855567416183129001619894418910441423107232662175743207820309299200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102690392911702707937495799817715786869004098638493666363024415369403226222228579363474621092663494275511657893689240292402691500134707449891932367344048215762665472 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082F03LogY) * q11EdgeS004G026082F03LogP6) / ((1 : Rat) - (q11EdgeS004G026082F03LogY ^ 2))))) + ((q11EdgeS004G026082F03LogUp - q11EdgeS004G026082F03LogDown) / q11EdgeS004G026082F03LogDown)) + ((q11EdgeS004G026082F03LogK : Rat) * L2.hi))) = N3.frac (3765371575949) 1099511627776 := root129_rup_cert (3765371575949 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G026082F03LogPositive.lo = N3.frac (3765371575947) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G026082F03LogPositive.hi = N3.frac (3765371575949) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3765371575947 : Int) * 1099511627776 = (3765371575947 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082F03LogY) * q11EdgeS004G026082F03LogP6) / ((1 : Rat) - (q11EdgeS004G026082F03LogY ^ 2))))) + ((q11EdgeS004G026082F03LogK : Rat) * L2.lo))) = q11EdgeS004G026082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3765371575949 : Int) * 1099511627776 = (3765371575949 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G026082F03LogY * q11EdgeS004G026082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082F03LogY) * q11EdgeS004G026082F03LogP6) / ((1 : Rat) - (q11EdgeS004G026082F03LogY ^ 2))))) + ((q11EdgeS004G026082F03LogUp - q11EdgeS004G026082F03LogDown) / q11EdgeS004G026082F03LogDown)) + ((q11EdgeS004G026082F03LogK : Rat) * L2.hi))) = q11EdgeS004G026082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G026082F03LogValue : QI := ⟨((3765371575947 : Rat) / 1099511627776), ((3765371575949 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G026082F03LogValue_exact : logI q11EdgeS004G026082F03LogArgument = q11EdgeS004G026082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G026082F03LogArgument q11EdgeS004G026082F03LogK q11EdgeS004G026082F03LogPositive q11EdgeS004G026082F03LogValue q11EdgeS004G026082F03LogK_exact q11EdgeS004G026082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F03LogArgument = N3.frac (1111218034145122379667050909713759053071571961) (36184343389018507536765812290630074025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (36184343389018507536765812290630074025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36184343389018507536765812290630074024999999 rfl
  have hInt7 : (0 : Int) * 36184343389018507536765812290630074025000000 < (1111218034145122379667050909713759053071571961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111218034145122379667050909713759053071571960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G026082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082F03LogPositive.lo = N3.frac (3765371575947) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G026082F03LogPositive.hi = N3.frac (3765371575949) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G026082F03LogValue.lo = N3.frac (3765371575947) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G026082F03LogValue.hi = N3.frac (3765371575949) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3765371575947 : Int) * 1099511627776 = (3765371575947 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G026082F03LogPositive.lo = q11EdgeS004G026082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3765371575949 : Int) * 1099511627776 = (3765371575949 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G026082F03LogPositive.hi = q11EdgeS004G026082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G026082F03AtanMagnitude : Rat := ((32933193748708538201781 : Rat) / 5159727091150000000000)
def q11EdgeS004G026082F03AtanReduced : Rat := ((5159727091150000000000 : Rat) / 32933193748708538201781)
def q11EdgeS004G026082F03AtanRatio : Rat := ((-12294285384108538201781 : Rat) / 136892502085984152807124)
def q11EdgeS004G026082F03AtanDown : Rat := ((-24686724125 : Rat) / 274877906944)
def q11EdgeS004G026082F03AtanUp : Rat := ((-98746896499 : Rat) / 1099511627776)
def q11EdgeS004G026082F03AtanIndex : Nat := 1
theorem q11EdgeS004G026082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G026082F03AtanArgument = q11EdgeS004G026082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G026082F03AtanArgument = N3.frac (32933193748708538201781) (5159727091150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt5 : (0 : Int) * 5159727091150000000000 ≤ (32933193748708538201781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32933193748708538201781 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G026082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G026082F03AtanMagnitude = N3.frac (32933193748708538201781) (5159727091150000000000) := rfl
  have hInt8 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32933193748708538201781 : Int) * 5159727091150000000000 = (32933193748708538201781 : Int) * 5159727091150000000000 := rfl
  have hBridge11 : q11EdgeS004G026082F03AtanArgument = q11EdgeS004G026082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G026082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G026082F03AtanMagnitude = q11EdgeS004G026082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G026082F03AtanMagnitude = N3.frac (32933193748708538201781) (5159727091150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt5 : (1 : Int) * 5159727091150000000000 < (32933193748708538201781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27773466657558538201780 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G026082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5159727091150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32933193748708538201781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32933193748708538201781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5159727091150000000000 * (32933193748708538201781 : Int) = (5159727091150000000000 : Int) * 1 * (32933193748708538201781 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G026082F03AtanMagnitude) = N3.frac (5159727091150000000000) (32933193748708538201781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G026082F03AtanReduced = N3.frac (5159727091150000000000) (32933193748708538201781) := rfl
  have hInt14 : (32933193748708538201781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (32933193748708538201781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5159727091150000000000 : Int) * 32933193748708538201781 = (5159727091150000000000 : Int) * 32933193748708538201781 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G026082F03AtanMagnitude) = q11EdgeS004G026082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G026082F03AtanIndex_exact : atIdx q11EdgeS004G026082F03AtanReduced = q11EdgeS004G026082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G026082F03AtanReduced = N3.frac (5159727091150000000000) (32933193748708538201781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (32933193748708538201781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32933193748708538201780 rfl
  have hInt12 : (1 : Int) * 32933193748708538201781 ≤ (5159727091150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8344622980491461798219 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (32933193748708538201781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32933193748708538201780 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (5159727091150000000000 : Int) * 8 < (3 : Int) * 32933193748708538201781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57521764516925614605342 rfl
  have hBridge25 : q11EdgeS004G026082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G026082F03AtanIndex]
theorem q11EdgeS004G026082F03AtanRatio_exact : (q11EdgeS004G026082F03AtanReduced - (q11EdgeS004G026082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G026082F03AtanReduced * ((q11EdgeS004G026082F03AtanIndex : Rat) / 4)) = q11EdgeS004G026082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G026082F03AtanReduced = N3.frac (5159727091150000000000) (32933193748708538201781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G026082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G026082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G026082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G026082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (32933193748708538201781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131732774994834152807124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5159727091150000000000 : Int) * 4 - (1 : Int) * 32933193748708538201781) * (131732774994834152807124 : Int) = (-12294285384108538201781 : Int) * 32933193748708538201781 * 4 := rfl
  have hBridge16 : (q11EdgeS004G026082F03AtanReduced - ((q11EdgeS004G026082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-12294285384108538201781) (131732774994834152807124) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (32933193748708538201781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32933193748708538201781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5159727091150000000000 : Int) * (1 : Int) * (32933193748708538201781 : Int) = (1289931772787500000000 : Int) * 32933193748708538201781 * 4 := rfl
  have hBridge22 : (q11EdgeS004G026082F03AtanReduced * ((q11EdgeS004G026082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1289931772787500000000) (32933193748708538201781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (32933193748708538201781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32933193748708538201781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 32933193748708538201781 + (1289931772787500000000 : Int) * 1) * (32933193748708538201781 : Int) = (34223125521496038201781 : Int) * 1 * 32933193748708538201781 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G026082F03AtanReduced * ((q11EdgeS004G026082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (34223125521496038201781) (32933193748708538201781) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (131732774994834152807124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (32933193748708538201781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (136892502085984152807124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34223125521496038201781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-12294285384108538201781 : Int) * 32933193748708538201781 * (136892502085984152807124 : Int) = (-12294285384108538201781 : Int) * 131732774994834152807124 * (34223125521496038201781 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G026082F03AtanReduced - ((q11EdgeS004G026082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082F03AtanReduced * ((q11EdgeS004G026082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-12294285384108538201781) (136892502085984152807124) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G026082F03AtanRatio = N3.frac (-12294285384108538201781) (136892502085984152807124) := rfl
  have hInt35 : (136892502085984152807124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (136892502085984152807124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-12294285384108538201781 : Int) * 136892502085984152807124 = (-12294285384108538201781 : Int) * 136892502085984152807124 := rfl
  have hBridge38 : ((q11EdgeS004G026082F03AtanReduced - ((q11EdgeS004G026082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082F03AtanReduced * ((q11EdgeS004G026082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G026082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G026082F03AtanDown_exact : rdn q11EdgeS004G026082F03AtanRatio = q11EdgeS004G026082F03AtanDown := by
  have hBridge1 : q11EdgeS004G026082F03AtanRatio = N3.frac (-12294285384108538201781) (136892502085984152807124) := rfl
  have hInt2 : 0 < (136892502085984152807124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-98746896500 : Int) * 136892502085984152807124 ≤ (-12294285384108538201781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86846996985150838396944 rfl
  have hInt4 : (-12294285384108538201781 : Int) * 1099511627776 < ((-98746896500 : Int)+1) * 136892502085984152807124 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50045505100833314410179 rfl
  have hBridge5 : (rdn q11EdgeS004G026082F03AtanRatio) = N3.frac (-98746896500) 1099511627776 := root129_rdn_cert (-98746896500 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082F03AtanDown = N3.frac (-24686724125) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-98746896500 : Int) * 274877906944 = (-24686724125 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G026082F03AtanRatio) = q11EdgeS004G026082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G026082F03AtanUp_exact : rup q11EdgeS004G026082F03AtanRatio = q11EdgeS004G026082F03AtanUp := by
  have hBridge1 : q11EdgeS004G026082F03AtanRatio = N3.frac (-12294285384108538201781) (136892502085984152807124) := rfl
  have hInt2 : 0 < (136892502085984152807124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-98746896499 : Int)-1) * 136892502085984152807124 < (-12294285384108538201781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86846996985150838396943 rfl
  have hInt4 : (-12294285384108538201781 : Int) * 1099511627776 ≤ (-98746896499 : Int) * 136892502085984152807124 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50045505100833314410180 rfl
  have hBridge5 : (rup q11EdgeS004G026082F03AtanRatio) = N3.frac (-98746896499) 1099511627776 := root129_rup_cert (-98746896499 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082F03AtanUp = N3.frac (-98746896499) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-98746896499 : Int) * 1099511627776 = (-98746896499 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G026082F03AtanRatio) = q11EdgeS004G026082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G026082F03AtanH0 : Rat := ((243147587202510617686295839881337127390768399504130479312373062366431117359803570473013049783805721850115720410382799 : Rat) / (99 * 2 ^ 380))
def q11EdgeS004G026082F03AtanH1 : Rat := ((1070379672224655074931508067327715658053845641507433041821630463314329281796821603088411530153 : Rat) / (99 * 2 ^ 304))
def q11EdgeS004G026082F03AtanH2 : Rat := ((42460055761010245647374453640058952381088351764560760872483425122805019 : Rat) / (495 * 2 ^ 228))
def q11EdgeS004G026082F03AtanH3 : Rat := ((561667823234530234082526039471208007906546522479 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G026082F03AtanH4 : Rat := ((825651591852842844469871 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G026082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082F03AtanP1 : Rat := ((609434348023857015625 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G026082F03AtanP2 : Rat := ((371410224551263673525864532194531494140625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G026082F03AtanP3 : Rat := ((226350148048793708981724368387100759283255870582767486572265625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G026082F03AtanP4 : Rat := ((137945554901220105238500069141283263940150307668451282320133517837584018707275390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G026082F03AtanP5 : Rat := ((84068759314014248499194377517311926343744588936293172365429297278157097923225638688541948795318603515625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G026082F03AtanP6 : Rat := ((51234389521710830501345306195446765608266666771699406816639369869514710569410935027394186747317528366693295538425445556640625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G026082F03AtanH6_exact : hsum (-q11EdgeS004G026082F03AtanDown ^ 2) 6 0 = q11EdgeS004G026082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G026082F03AtanDown = N3.frac (-24686724125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24686724125 : Int) * (-24686724125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (609434348023857015625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanDown) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F03AtanDown ^ 2) = (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanDown) := pow_two q11EdgeS004G026082F03AtanDown
  have hBridge8 : (q11EdgeS004G026082F03AtanDown ^ 2) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F03AtanDown ^ 2)) = N3.frac (-609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G026082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G026082F03AtanH5_exact : hsum (-q11EdgeS004G026082F03AtanDown ^ 2) 5 1 = q11EdgeS004G026082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G026082F03AtanDown = N3.frac (-24686724125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24686724125 : Int) * (-24686724125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (609434348023857015625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanDown) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F03AtanDown ^ 2) = (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanDown) := pow_two q11EdgeS004G026082F03AtanDown
  have hBridge8 : (q11EdgeS004G026082F03AtanDown ^ 2) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F03AtanDown ^ 2)) = N3.frac (-609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-609434348023857015625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F03AtanDown ^ 2)) * q11EdgeS004G026082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082F03AtanDown ^ 2)) * q11EdgeS004G026082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082F03AtanDown ^ 2)) * q11EdgeS004G026082F03AtanH6)) = q11EdgeS004G026082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F03AtanDown ^ 2) 5 0 q11EdgeS004G026082F03AtanH6 q11EdgeS004G026082F03AtanH5 q11EdgeS004G026082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7ffe621759c62a8d : q11EdgeS004G026082F03AtanH4 = N3.frac (825651591852842844469871) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G026082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F03AtanH4_exact : hsum (-q11EdgeS004G026082F03AtanDown ^ 2) 4 2 = q11EdgeS004G026082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G026082F03AtanDown = N3.frac (-24686724125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24686724125 : Int) * (-24686724125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (609434348023857015625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanDown) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F03AtanDown ^ 2) = (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanDown) := pow_two q11EdgeS004G026082F03AtanDown
  have hBridge8 : (q11EdgeS004G026082F03AtanDown ^ 2) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F03AtanDown ^ 2)) = N3.frac (-609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F03AtanH4 = N3.frac (825651591852842844469871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7ffe621759c62a8d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-609434348023857015625 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-609434348023857015625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F03AtanDown ^ 2)) * q11EdgeS004G026082F03AtanH5) = N3.frac (-609434348023857015625) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-609434348023857015625 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (825651591852842844469871 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082F03AtanDown ^ 2)) * q11EdgeS004G026082F03AtanH5)) = N3.frac (825651591852842844469871) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (825651591852842844469871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (825651591852842844469871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082F03AtanDown ^ 2)) * q11EdgeS004G026082F03AtanH5)) = q11EdgeS004G026082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F03AtanDown ^ 2) 4 1 q11EdgeS004G026082F03AtanH5 q11EdgeS004G026082F03AtanH4 q11EdgeS004G026082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_707835a86f2dc5c7 : q11EdgeS004G026082F03AtanH3 = N3.frac (561667823234530234082526039471208007906546522479) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G026082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F03AtanH3_exact : hsum (-q11EdgeS004G026082F03AtanDown ^ 2) 3 3 = q11EdgeS004G026082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G026082F03AtanDown = N3.frac (-24686724125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24686724125 : Int) * (-24686724125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (609434348023857015625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanDown) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F03AtanDown ^ 2) = (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanDown) := pow_two q11EdgeS004G026082F03AtanDown
  have hBridge8 : (q11EdgeS004G026082F03AtanDown ^ 2) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F03AtanDown ^ 2)) = N3.frac (-609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F03AtanH3 = N3.frac (561667823234530234082526039471208007906546522479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_707835a86f2dc5c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F03AtanH4 = N3.frac (825651591852842844469871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7ffe621759c62a8d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-609434348023857015625 : Int) * (825651591852842844469871 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-503180439575696973793600632970295157288734375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F03AtanDown ^ 2)) * q11EdgeS004G026082F03AtanH4) = N3.frac (-503180439575696973793600632970295157288734375) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-503180439575696973793600632970295157288734375 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561667823234530234082526039471208007906546522479 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082F03AtanDown ^ 2)) * q11EdgeS004G026082F03AtanH4)) = N3.frac (561667823234530234082526039471208007906546522479) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561667823234530234082526039471208007906546522479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561667823234530234082526039471208007906546522479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082F03AtanDown ^ 2)) * q11EdgeS004G026082F03AtanH4)) = q11EdgeS004G026082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F03AtanDown ^ 2) 3 2 q11EdgeS004G026082F03AtanH4 q11EdgeS004G026082F03AtanH3 q11EdgeS004G026082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_655ff49a29a6664f : q11EdgeS004G026082F03AtanH2 = N3.frac (42460055761010245647374453640058952381088351764560760872483425122805019) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G026082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F03AtanH2_exact : hsum (-q11EdgeS004G026082F03AtanDown ^ 2) 2 4 = q11EdgeS004G026082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G026082F03AtanDown = N3.frac (-24686724125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24686724125 : Int) * (-24686724125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (609434348023857015625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanDown) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F03AtanDown ^ 2) = (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanDown) := pow_two q11EdgeS004G026082F03AtanDown
  have hBridge8 : (q11EdgeS004G026082F03AtanDown ^ 2) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F03AtanDown ^ 2)) = N3.frac (-609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F03AtanH2 = N3.frac (42460055761010245647374453640058952381088351764560760872483425122805019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_655ff49a29a6664f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F03AtanH3 = N3.frac (561667823234530234082526039471208007906546522479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_707835a86f2dc5c7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-609434348023857015625 : Int) * (561667823234530234082526039471208007906546522479 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-48899951951273557475619651556028521190577000148701187516938702390625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F03AtanDown ^ 2)) * q11EdgeS004G026082F03AtanH3) = N3.frac (-48899951951273557475619651556028521190577000148701187516938702390625) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-48899951951273557475619651556028521190577000148701187516938702390625 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42460055761010245647374453640058952381088351764560760872483425122805019 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082F03AtanDown ^ 2)) * q11EdgeS004G026082F03AtanH3)) = N3.frac (42460055761010245647374453640058952381088351764560760872483425122805019) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42460055761010245647374453640058952381088351764560760872483425122805019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42460055761010245647374453640058952381088351764560760872483425122805019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082F03AtanDown ^ 2)) * q11EdgeS004G026082F03AtanH3)) = q11EdgeS004G026082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F03AtanDown ^ 2) 2 3 q11EdgeS004G026082F03AtanH3 q11EdgeS004G026082F03AtanH2 q11EdgeS004G026082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_baa3afd21e26ea78 : q11EdgeS004G026082F03AtanH1 = N3.frac (1070379672224655074931508067327715658053845641507433041821630463314329281796821603088411530153) (((99 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G026082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F03AtanH1_exact : hsum (-q11EdgeS004G026082F03AtanDown ^ 2) 1 5 = q11EdgeS004G026082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G026082F03AtanDown = N3.frac (-24686724125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24686724125 : Int) * (-24686724125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (609434348023857015625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanDown) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F03AtanDown ^ 2) = (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanDown) := pow_two q11EdgeS004G026082F03AtanDown
  have hBridge8 : (q11EdgeS004G026082F03AtanDown ^ 2) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F03AtanDown ^ 2)) = N3.frac (-609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F03AtanH1 = N3.frac (1070379672224655074931508067327715658053845641507433041821630463314329281796821603088411530153) (((99 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_baa3afd21e26ea78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F03AtanH2 = N3.frac (42460055761010245647374453640058952381088351764560760872483425122805019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_655ff49a29a6664f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-609434348023857015625 : Int) * (42460055761010245647374453640058952381088351764560760872483425122805019 : Int) * (((99 * 2 ^ 304 : Nat) : Int) : Int) = (-5175323279953578618231256152436010981329670348181298514251693944784044478220177776422284375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F03AtanDown ^ 2)) * q11EdgeS004G026082F03AtanH2) = N3.frac (-5175323279953578618231256152436010981329670348181298514251693944784044478220177776422284375) (((99 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 304 : Nat) : Int) + (-5175323279953578618231256152436010981329670348181298514251693944784044478220177776422284375 : Int) * 3) * (((99 * 2 ^ 304 : Nat) : Int) : Int) = (1070379672224655074931508067327715658053845641507433041821630463314329281796821603088411530153 : Int) * 3 * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082F03AtanDown ^ 2)) * q11EdgeS004G026082F03AtanH2)) = N3.frac (1070379672224655074931508067327715658053845641507433041821630463314329281796821603088411530153) (((99 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (1070379672224655074931508067327715658053845641507433041821630463314329281796821603088411530153 : Int) * ((99 * 2 ^ 304 : Nat) : Int) = (1070379672224655074931508067327715658053845641507433041821630463314329281796821603088411530153 : Int) * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082F03AtanDown ^ 2)) * q11EdgeS004G026082F03AtanH2)) = q11EdgeS004G026082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F03AtanDown ^ 2) 1 4 q11EdgeS004G026082F03AtanH2 q11EdgeS004G026082F03AtanH1 q11EdgeS004G026082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4d2f71541a8b9313 : q11EdgeS004G026082F03AtanH0 = N3.frac (243147587202510617686295839881337127390768399504130479312373062366431117359803570473013049783805721850115720410382799) (((99 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G026082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F03AtanH0_exact : hsum (-q11EdgeS004G026082F03AtanDown ^ 2) 0 6 = q11EdgeS004G026082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G026082F03AtanDown = N3.frac (-24686724125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24686724125 : Int) * (-24686724125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (609434348023857015625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanDown) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082F03AtanDown ^ 2) = (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanDown) := pow_two q11EdgeS004G026082F03AtanDown
  have hBridge8 : (q11EdgeS004G026082F03AtanDown ^ 2) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082F03AtanDown ^ 2)) = N3.frac (-609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082F03AtanH0 = N3.frac (243147587202510617686295839881337127390768399504130479312373062366431117359803570473013049783805721850115720410382799) (((99 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4d2f71541a8b9313
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082F03AtanH1 = N3.frac (1070379672224655074931508067327715658053845641507433041821630463314329281796821603088411530153) (((99 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_baa3afd21e26ea78
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-609434348023857015625 : Int) * (1070379672224655074931508067327715658053845641507433041821630463314329281796821603088411530153 : Int) * (((99 * 2 ^ 380 : Nat) : Int) : Int) = (-652326137680222439680720738301483028162487231874471945557003072339286101335420185112722668294693677375290279640625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082F03AtanDown ^ 2)) * q11EdgeS004G026082F03AtanH1) = N3.frac (-652326137680222439680720738301483028162487231874471945557003072339286101335420185112722668294693677375290279640625) (((99 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 380 : Nat) : Int) + (-652326137680222439680720738301483028162487231874471945557003072339286101335420185112722668294693677375290279640625 : Int) * 1) * (((99 * 2 ^ 380 : Nat) : Int) : Int) = (243147587202510617686295839881337127390768399504130479312373062366431117359803570473013049783805721850115720410382799 : Int) * 1 * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082F03AtanDown ^ 2)) * q11EdgeS004G026082F03AtanH1)) = N3.frac (243147587202510617686295839881337127390768399504130479312373062366431117359803570473013049783805721850115720410382799) (((99 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (243147587202510617686295839881337127390768399504130479312373062366431117359803570473013049783805721850115720410382799 : Int) * ((99 * 2 ^ 380 : Nat) : Int) = (243147587202510617686295839881337127390768399504130479312373062366431117359803570473013049783805721850115720410382799 : Int) * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082F03AtanDown ^ 2)) * q11EdgeS004G026082F03AtanH1)) = q11EdgeS004G026082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082F03AtanDown ^ 2) 0 5 q11EdgeS004G026082F03AtanH1 q11EdgeS004G026082F03AtanH0 q11EdgeS004G026082F03AtanH1_exact hBridge33
theorem q11EdgeS004G026082F03AtanP0_exact : (q11EdgeS004G026082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G026082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G026082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_083ba84cc2f6e0d4 : q11EdgeS004G026082F03AtanP1 = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G026082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F03AtanP1_exact : (q11EdgeS004G026082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G026082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G026082F03AtanP1 = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_083ba84cc2f6e0d4
  have hBridge2 : q11EdgeS004G026082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082F03AtanDown = N3.frac (-24686724125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24686724125 : Int) * (-24686724125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (609434348023857015625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanDown) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F03AtanDown ^ 2) = (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanDown) := pow_two q11EdgeS004G026082F03AtanDown
  have hBridge10 : (q11EdgeS004G026082F03AtanDown ^ 2) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (609434348023857015625 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (609434348023857015625 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F03AtanP0 * (q11EdgeS004G026082F03AtanDown ^ 2)) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (609434348023857015625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (609434348023857015625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F03AtanP0 * (q11EdgeS004G026082F03AtanDown ^ 2)) = q11EdgeS004G026082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F03AtanDown ^ 2) 0 q11EdgeS004G026082F03AtanP0 q11EdgeS004G026082F03AtanP1 q11EdgeS004G026082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4f136c7fd4d67c41 : q11EdgeS004G026082F03AtanP2 = N3.frac (371410224551263673525864532194531494140625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G026082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F03AtanP2_exact : (q11EdgeS004G026082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G026082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G026082F03AtanP2 = N3.frac (371410224551263673525864532194531494140625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4f136c7fd4d67c41
  have hBridge2 : q11EdgeS004G026082F03AtanP1 = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_083ba84cc2f6e0d4
  have hBridge3 : q11EdgeS004G026082F03AtanDown = N3.frac (-24686724125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24686724125 : Int) * (-24686724125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (609434348023857015625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanDown) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F03AtanDown ^ 2) = (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanDown) := pow_two q11EdgeS004G026082F03AtanDown
  have hBridge10 : (q11EdgeS004G026082F03AtanDown ^ 2) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (609434348023857015625 : Int) * (609434348023857015625 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (371410224551263673525864532194531494140625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F03AtanP1 * (q11EdgeS004G026082F03AtanDown ^ 2)) = N3.frac (371410224551263673525864532194531494140625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (371410224551263673525864532194531494140625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (371410224551263673525864532194531494140625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F03AtanP1 * (q11EdgeS004G026082F03AtanDown ^ 2)) = q11EdgeS004G026082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F03AtanDown ^ 2) 1 q11EdgeS004G026082F03AtanP1 q11EdgeS004G026082F03AtanP2 q11EdgeS004G026082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9b21c1ad1780b0a3 : q11EdgeS004G026082F03AtanP3 = N3.frac (226350148048793708981724368387100759283255870582767486572265625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G026082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F03AtanP3_exact : (q11EdgeS004G026082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G026082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G026082F03AtanP3 = N3.frac (226350148048793708981724368387100759283255870582767486572265625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9b21c1ad1780b0a3
  have hBridge2 : q11EdgeS004G026082F03AtanP2 = N3.frac (371410224551263673525864532194531494140625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4f136c7fd4d67c41
  have hBridge3 : q11EdgeS004G026082F03AtanDown = N3.frac (-24686724125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24686724125 : Int) * (-24686724125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (609434348023857015625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanDown) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F03AtanDown ^ 2) = (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanDown) := pow_two q11EdgeS004G026082F03AtanDown
  have hBridge10 : (q11EdgeS004G026082F03AtanDown ^ 2) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (371410224551263673525864532194531494140625 : Int) * (609434348023857015625 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (226350148048793708981724368387100759283255870582767486572265625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F03AtanP2 * (q11EdgeS004G026082F03AtanDown ^ 2)) = N3.frac (226350148048793708981724368387100759283255870582767486572265625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (226350148048793708981724368387100759283255870582767486572265625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (226350148048793708981724368387100759283255870582767486572265625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F03AtanP2 * (q11EdgeS004G026082F03AtanDown ^ 2)) = q11EdgeS004G026082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F03AtanDown ^ 2) 2 q11EdgeS004G026082F03AtanP2 q11EdgeS004G026082F03AtanP3 q11EdgeS004G026082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3c93e2fe73ab89dd : q11EdgeS004G026082F03AtanP4 = N3.frac (137945554901220105238500069141283263940150307668451282320133517837584018707275390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G026082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F03AtanP4_exact : (q11EdgeS004G026082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G026082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G026082F03AtanP4 = N3.frac (137945554901220105238500069141283263940150307668451282320133517837584018707275390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3c93e2fe73ab89dd
  have hBridge2 : q11EdgeS004G026082F03AtanP3 = N3.frac (226350148048793708981724368387100759283255870582767486572265625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9b21c1ad1780b0a3
  have hBridge3 : q11EdgeS004G026082F03AtanDown = N3.frac (-24686724125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24686724125 : Int) * (-24686724125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (609434348023857015625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanDown) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F03AtanDown ^ 2) = (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanDown) := pow_two q11EdgeS004G026082F03AtanDown
  have hBridge10 : (q11EdgeS004G026082F03AtanDown ^ 2) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (226350148048793708981724368387100759283255870582767486572265625 : Int) * (609434348023857015625 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (137945554901220105238500069141283263940150307668451282320133517837584018707275390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F03AtanP3 * (q11EdgeS004G026082F03AtanDown ^ 2)) = N3.frac (137945554901220105238500069141283263940150307668451282320133517837584018707275390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137945554901220105238500069141283263940150307668451282320133517837584018707275390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (137945554901220105238500069141283263940150307668451282320133517837584018707275390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F03AtanP3 * (q11EdgeS004G026082F03AtanDown ^ 2)) = q11EdgeS004G026082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F03AtanDown ^ 2) 3 q11EdgeS004G026082F03AtanP3 q11EdgeS004G026082F03AtanP4 q11EdgeS004G026082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6233a496351c5c5b : q11EdgeS004G026082F03AtanP5 = N3.frac (84068759314014248499194377517311926343744588936293172365429297278157097923225638688541948795318603515625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G026082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F03AtanP5_exact : (q11EdgeS004G026082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G026082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G026082F03AtanP5 = N3.frac (84068759314014248499194377517311926343744588936293172365429297278157097923225638688541948795318603515625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6233a496351c5c5b
  have hBridge2 : q11EdgeS004G026082F03AtanP4 = N3.frac (137945554901220105238500069141283263940150307668451282320133517837584018707275390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3c93e2fe73ab89dd
  have hBridge3 : q11EdgeS004G026082F03AtanDown = N3.frac (-24686724125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24686724125 : Int) * (-24686724125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (609434348023857015625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanDown) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F03AtanDown ^ 2) = (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanDown) := pow_two q11EdgeS004G026082F03AtanDown
  have hBridge10 : (q11EdgeS004G026082F03AtanDown ^ 2) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (137945554901220105238500069141283263940150307668451282320133517837584018707275390625 : Int) * (609434348023857015625 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (84068759314014248499194377517311926343744588936293172365429297278157097923225638688541948795318603515625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F03AtanP4 * (q11EdgeS004G026082F03AtanDown ^ 2)) = N3.frac (84068759314014248499194377517311926343744588936293172365429297278157097923225638688541948795318603515625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84068759314014248499194377517311926343744588936293172365429297278157097923225638688541948795318603515625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (84068759314014248499194377517311926343744588936293172365429297278157097923225638688541948795318603515625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F03AtanP4 * (q11EdgeS004G026082F03AtanDown ^ 2)) = q11EdgeS004G026082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F03AtanDown ^ 2) 4 q11EdgeS004G026082F03AtanP4 q11EdgeS004G026082F03AtanP5 q11EdgeS004G026082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aa04abd36677c469 : q11EdgeS004G026082F03AtanP6 = N3.frac (51234389521710830501345306195446765608266666771699406816639369869514710569410935027394186747317528366693295538425445556640625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G026082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F03AtanP6_exact : (q11EdgeS004G026082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G026082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G026082F03AtanP6 = N3.frac (51234389521710830501345306195446765608266666771699406816639369869514710569410935027394186747317528366693295538425445556640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_aa04abd36677c469
  have hBridge2 : q11EdgeS004G026082F03AtanP5 = N3.frac (84068759314014248499194377517311926343744588936293172365429297278157097923225638688541948795318603515625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6233a496351c5c5b
  have hBridge3 : q11EdgeS004G026082F03AtanDown = N3.frac (-24686724125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24686724125 : Int) * (-24686724125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (609434348023857015625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanDown) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082F03AtanDown ^ 2) = (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanDown) := pow_two q11EdgeS004G026082F03AtanDown
  have hBridge10 : (q11EdgeS004G026082F03AtanDown ^ 2) = N3.frac (609434348023857015625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (84068759314014248499194377517311926343744588936293172365429297278157097923225638688541948795318603515625 : Int) * (609434348023857015625 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (51234389521710830501345306195446765608266666771699406816639369869514710569410935027394186747317528366693295538425445556640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082F03AtanP5 * (q11EdgeS004G026082F03AtanDown ^ 2)) = N3.frac (51234389521710830501345306195446765608266666771699406816639369869514710569410935027394186747317528366693295538425445556640625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51234389521710830501345306195446765608266666771699406816639369869514710569410935027394186747317528366693295538425445556640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (51234389521710830501345306195446765608266666771699406816639369869514710569410935027394186747317528366693295538425445556640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082F03AtanP5 * (q11EdgeS004G026082F03AtanDown ^ 2)) = q11EdgeS004G026082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082F03AtanDown ^ 2) 5 q11EdgeS004G026082F03AtanP5 q11EdgeS004G026082F03AtanP6 q11EdgeS004G026082F03AtanP5_exact hBridge19
def q11EdgeS004G026082F03AtanSeries : QI := ⟨((-5895986099186117282179428694972847779399838201820042450342788588046802255034766824173410770387559762971973815201705405899639634587498487202222401506375 : Rat) / (1287 * 2 ^ 494)), ((-5895986099125998597907160763949900029282667736102930144975334377030061783233106583002410068894505701744822305570096565513336749985824384289390439052217 : Rat) / (1287 * 2 ^ 494))⟩
def q11EdgeS004G026082F03AtanShifted : QI := ⟨((4878015518603175248353679950402792445073780147568321644278598069104823929322597855853557662252852845807878216697597649665817991525492217796519941316532855308488588813 : Rat) / (613689422607421875 * 2 ^ 494)), ((4878015518631842070979755508843129962789121447977828112465294733584096287169664432754810925066995342861674521713801195334760971542643768813677457314830941547284611571 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS004G026082F03AtanPositive : QI := ⟨((44426463370349195686189100813635689051831303601625000930650130220184449004477015489350360814349227892538297223125520295383512666986222861568314942332181292492287950349 : Rat) / (613689422607421875 * 2 ^ 494)), ((44426463370377862508972117402711053210241493169016687283035984924101604872916102964964030226689192200259860479494954863196311008735923253353692831170293598386911920627 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS004G026082F03AtanValue : QI := ⟨((48632331897 : Rat) / 34359738368), ((778117310353 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_78f9156e9516c5e4 : q11EdgeS004G026082F03AtanSeries.lo = N3.frac (-5895986099186117282179428694972847779399838201820042450342788588046802255034766824173410770387559762971973815201705405899639634587498487202222401506375) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G026082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab3d9b766a1a17de : q11EdgeS004G026082F03AtanSeries.hi = N3.frac (-5895986099125998597907160763949900029282667736102930144975334377030061783233106583002410068894505701744822305570096565513336749985824384289390439052217) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G026082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F03AtanSeries_exact : atser q11EdgeS004G026082F03AtanRatio = q11EdgeS004G026082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G026082F03AtanRatio q11EdgeS004G026082F03AtanDown q11EdgeS004G026082F03AtanUp q11EdgeS004G026082F03AtanH0 q11EdgeS004G026082F03AtanP6 q11EdgeS004G026082F03AtanSeries
    q11EdgeS004G026082F03AtanDown_exact q11EdgeS004G026082F03AtanUp_exact q11EdgeS004G026082F03AtanH0_exact q11EdgeS004G026082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F03AtanDown = N3.frac (-24686724125) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G026082F03AtanUp = N3.frac (-98746896499) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G026082F03AtanH0 = N3.frac (243147587202510617686295839881337127390768399504130479312373062366431117359803570473013049783805721850115720410382799) (((99 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4d2f71541a8b9313
  have hBridge7 : q11EdgeS004G026082F03AtanP6 = N3.frac (51234389521710830501345306195446765608266666771699406816639369869514710569410935027394186747317528366693295538425445556640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_aa04abd36677c469
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-24686724125 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24686724124 rfl
  have hBridge11 : q11EdgeS004G026082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (-24686724125 : Int) * (243147587202510617686295839881337127390768399504130479312373062366431117359803570473013049783805721850115720410382799 : Int) * (((99 * 2 ^ 418 : Nat) : Int) : Int) = (-6002517406927760126204931192285742400015880550326255940788573489721504655076969108457268917537702747910291389096751944558325875 : Int) * 274877906944 * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanH0) = N3.frac (-6002517406927760126204931192285742400015880550326255940788573489721504655076969108457268917537702747910291389096751944558325875) (((99 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G026082F03AtanDown) = N3.frac (24686724125) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-24686724125) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (24686724125 : Int) * (51234389521710830501345306195446765608266666771699406816639369869514710569410935027394186747317528366693295538425445556640625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1264809239835265970611347015410647633694817022026247613508520583582546907456269416779579605859758906565419225444202311336994171142578125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G026082F03AtanDown) * q11EdgeS004G026082F03AtanP6) = N3.frac (1264809239835265970611347015410647633694817022026247613508520583582546907456269416779579605859758906565419225444202311336994171142578125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1264809239835265970611347015410647633694817022026247613508520583582546907456269416779579605859758906565419225444202311336994171142578125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1264809239835265970611347015410647633694817022026247613508520583582546907456269416779579605859758906565419225444202311336994171142578125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G026082F03AtanDown) * q11EdgeS004G026082F03AtanP6) / (13 : Rat)) = N3.frac (1264809239835265970611347015410647633694817022026247613508520583582546907456269416779579605859758906565419225444202311336994171142578125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt33 : ((-6002517406927760126204931192285742400015880550326255940788573489721504655076969108457268917537702747910291389096751944558325875 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1264809239835265970611347015410647633694817022026247613508520583582546907456269416779579605859758906565419225444202311336994171142578125 : Int) * ((99 * 2 ^ 418 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (-5895986099186117282179428694972847779399838201820042450342788588046802255034766824173410770387559762971973815201705405899639634587498487202222401506375 : Int) * ((99 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanH0) - (((-q11EdgeS004G026082F03AtanDown) * q11EdgeS004G026082F03AtanP6) / (13 : Rat))) = N3.frac (-5895986099186117282179428694972847779399838201820042450342788588046802255034766824173410770387559762971973815201705405899639634587498487202222401506375) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt38 : ((-6002517406927760126204931192285742400015880550326255940788573489721504655076969108457268917537702747910291389096751944558325875 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1264809239835265970611347015410647633694817022026247613508520583582546907456269416779579605859758906565419225444202311336994171142578125 : Int) * ((99 * 2 ^ 418 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (-5895986099185866849949941312310666732690786893588570876572427391019327567959217479885734429043037406210013582938205452893001682529853762356336171037625 : Int) * ((99 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanH0) + (((-q11EdgeS004G026082F03AtanDown) * q11EdgeS004G026082F03AtanP6) / (13 : Rat))) = N3.frac (-5895986099185866849949941312310666732690786893588570876572427391019327567959217479885734429043037406210013582938205452893001682529853762356336171037625) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-98746896499 : Int) * 274877906944 - (-24686724125 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G026082F03AtanUp - q11EdgeS004G026082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt48 : ((-5895986099185866849949941312310666732690786893588570876572427391019327567959217479885734429043037406210013582938205452893001682529853762356336171037625 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 494 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (-5895986099125998597907160763949900029282667736102930144975334377030061783233106583002410068894505701744822305570096565513336749985824384289390439052217 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanH0) + (((-q11EdgeS004G026082F03AtanDown) * q11EdgeS004G026082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G026082F03AtanUp - q11EdgeS004G026082F03AtanDown)) = N3.frac (-5895986099125998597907160763949900029282667736102930144975334377030061783233106583002410068894505701744822305570096565513336749985824384289390439052217) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G026082F03AtanSeries.lo = N3.frac (-5895986099186117282179428694972847779399838201820042450342788588046802255034766824173410770387559762971973815201705405899639634587498487202222401506375) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_78f9156e9516c5e4
  have hBridge53 : q11EdgeS004G026082F03AtanSeries.hi = N3.frac (-5895986099125998597907160763949900029282667736102930144975334377030061783233106583002410068894505701744822305570096565513336749985824384289390439052217) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ab3d9b766a1a17de
  have hInt54 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt56 : (-5895986099186117282179428694972847779399838201820042450342788588046802255034766824173410770387559762971973815201705405899639634587498487202222401506375 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (-5895986099186117282179428694972847779399838201820042450342788588046802255034766824173410770387559762971973815201705405899639634587498487202222401506375 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanH0) - (((-q11EdgeS004G026082F03AtanDown) * q11EdgeS004G026082F03AtanP6) / (13 : Rat))) = q11EdgeS004G026082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt60 : (-5895986099125998597907160763949900029282667736102930144975334377030061783233106583002410068894505701744822305570096565513336749985824384289390439052217 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (-5895986099125998597907160763949900029282667736102930144975334377030061783233106583002410068894505701744822305570096565513336749985824384289390439052217 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G026082F03AtanDown * q11EdgeS004G026082F03AtanH0) + (((-q11EdgeS004G026082F03AtanDown) * q11EdgeS004G026082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G026082F03AtanUp - q11EdgeS004G026082F03AtanDown)) = q11EdgeS004G026082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_43dfab78497ce48f : q11EdgeS004G026082F03AtanShifted.lo = N3.frac (4878015518603175248353679950402792445073780147568321644278598069104823929322597855853557662252852845807878216697597649665817991525492217796519941316532855308488588813) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G026082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44d4a0f43f61a235 : q11EdgeS004G026082F03AtanShifted.hi = N3.frac (4878015518631842070979755508843129962789121447977828112465294733584096287169664432754810925066995342861674521713801195334760971542643768813677457314830941547284611571) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G026082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F03AtanShifted_exact : atanS q11EdgeS004G026082F03AtanReduced = q11EdgeS004G026082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G026082F03AtanReduced q11EdgeS004G026082F03AtanRatio q11EdgeS004G026082F03AtanIndex q11EdgeS004G026082F03AtanSeries q11EdgeS004G026082F03AtanShifted
    q11EdgeS004G026082F03AtanIndex_exact q11EdgeS004G026082F03AtanRatio_exact q11EdgeS004G026082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G026082F03AtanSeries.lo = N3.frac (-5895986099186117282179428694972847779399838201820042450342788588046802255034766824173410770387559762971973815201705405899639634587498487202222401506375) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_78f9156e9516c5e4
  have hBridge9 : q11EdgeS004G026082F03AtanSeries.hi = N3.frac (-5895986099125998597907160763949900029282667736102930144975334377030061783233106583002410068894505701744822305570096565513336749985824384289390439052217) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ab3d9b766a1a17de
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) + (-5895986099186117282179428694972847779399838201820042450342788588046802255034766824173410770387559762971973815201705405899639634587498487202222401506375 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (4878015518603175248353679950402792445073780147568321644278598069104823929322597855853557662252852845807878216697597649665817991525492217796519941316532855308488588813 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G026082F03AtanSeries.lo) = N3.frac (4878015518603175248353679950402792445073780147568321644278598069104823929322597855853557662252852845807878216697597649665817991525492217796519941316532855308488588813) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) + (-5895986099125998597907160763949900029282667736102930144975334377030061783233106583002410068894505701744822305570096565513336749985824384289390439052217 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (4878015518631842070979755508843129962789121447977828112465294733584096287169664432754810925066995342861674521713801195334760971542643768813677457314830941547284611571 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G026082F03AtanSeries.hi) = N3.frac (4878015518631842070979755508843129962789121447977828112465294733584096287169664432754810925066995342861674521713801195334760971542643768813677457314830941547284611571) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G026082F03AtanShifted.lo = N3.frac (4878015518603175248353679950402792445073780147568321644278598069104823929322597855853557662252852845807878216697597649665817991525492217796519941316532855308488588813) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_43dfab78497ce48f
  have hBridge21 : q11EdgeS004G026082F03AtanShifted.hi = N3.frac (4878015518631842070979755508843129962789121447977828112465294733584096287169664432754810925066995342861674521713801195334760971542643768813677457314830941547284611571) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_44d4a0f43f61a235
  have hInt22 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (4878015518603175248353679950402792445073780147568321644278598069104823929322597855853557662252852845807878216697597649665817991525492217796519941316532855308488588813 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (4878015518603175248353679950402792445073780147568321644278598069104823929322597855853557662252852845807878216697597649665817991525492217796519941316532855308488588813 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G026082F03AtanSeries.lo) = q11EdgeS004G026082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (4878015518631842070979755508843129962789121447977828112465294733584096287169664432754810925066995342861674521713801195334760971542643768813677457314830941547284611571 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (4878015518631842070979755508843129962789121447977828112465294733584096287169664432754810925066995342861674521713801195334760971542643768813677457314830941547284611571 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G026082F03AtanSeries.hi) = q11EdgeS004G026082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G026082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_68d72805e097c93b : q11EdgeS004G026082F03AtanPositive.lo = N3.frac (44426463370349195686189100813635689051831303601625000930650130220184449004477015489350360814349227892538297223125520295383512666986222861568314942332181292492287950349) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G026082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b0ac6517edfa694e : q11EdgeS004G026082F03AtanPositive.hi = N3.frac (44426463370377862508972117402711053210241493169016687283035984924101604872916102964964030226689192200259860479494954863196311008735923253353692831170293598386911920627) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G026082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082F03AtanPositive_exact : atanP q11EdgeS004G026082F03AtanMagnitude = q11EdgeS004G026082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G026082F03AtanMagnitude q11EdgeS004G026082F03AtanReduced q11EdgeS004G026082F03AtanShifted q11EdgeS004G026082F03AtanPositive
    q11EdgeS004G026082F03AtanReduced_exact q11EdgeS004G026082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F03AtanMagnitude = N3.frac (32933193748708538201781) (5159727091150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt7 : (1 : Int) * 5159727091150000000000 < (32933193748708538201781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27773466657558538201780 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G026082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G026082F03AtanShifted.lo = N3.frac (4878015518603175248353679950402792445073780147568321644278598069104823929322597855853557662252852845807878216697597649665817991525492217796519941316532855308488588813) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_43dfab78497ce48f
  have hBridge24 : q11EdgeS004G026082F03AtanShifted.hi = N3.frac (4878015518631842070979755508843129962789121447977828112465294733584096287169664432754810925066995342861674521713801195334760971542643768813677457314830941547284611571) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_44d4a0f43f61a235
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (4878015518631842070979755508843129962789121447977828112465294733584096287169664432754810925066995342861674521713801195334760971542643768813677457314830941547284611571 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (44426463370349195686189100813635689051831303601625000930650130220184449004477015489350360814349227892538297223125520295383512666986222861568314942332181292492287950349 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G026082F03AtanShifted.hi) = N3.frac (44426463370349195686189100813635689051831303601625000930650130220184449004477015489350360814349227892538297223125520295383512666986222861568314942332181292492287950349) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (4878015518603175248353679950402792445073780147568321644278598069104823929322597855853557662252852845807878216697597649665817991525492217796519941316532855308488588813 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (44426463370377862508972117402711053210241493169016687283035984924101604872916102964964030226689192200259860479494954863196311008735923253353692831170293598386911920627 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G026082F03AtanShifted.lo) = N3.frac (44426463370377862508972117402711053210241493169016687283035984924101604872916102964964030226689192200259860479494954863196311008735923253353692831170293598386911920627) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G026082F03AtanPositive.lo = N3.frac (44426463370349195686189100813635689051831303601625000930650130220184449004477015489350360814349227892538297223125520295383512666986222861568314942332181292492287950349) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_68d72805e097c93b
  have hBridge46 : q11EdgeS004G026082F03AtanPositive.hi = N3.frac (44426463370377862508972117402711053210241493169016687283035984924101604872916102964964030226689192200259860479494954863196311008735923253353692831170293598386911920627) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b0ac6517edfa694e
  have hInt47 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (44426463370349195686189100813635689051831303601625000930650130220184449004477015489350360814349227892538297223125520295383512666986222861568314942332181292492287950349 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (44426463370349195686189100813635689051831303601625000930650130220184449004477015489350360814349227892538297223125520295383512666986222861568314942332181292492287950349 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G026082F03AtanShifted.hi) = q11EdgeS004G026082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (44426463370377862508972117402711053210241493169016687283035984924101604872916102964964030226689192200259860479494954863196311008735923253353692831170293598386911920627 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (44426463370377862508972117402711053210241493169016687283035984924101604872916102964964030226689192200259860479494954863196311008735923253353692831170293598386911920627 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G026082F03AtanShifted.lo) = q11EdgeS004G026082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G026082F03AtanValue_exact : atanI q11EdgeS004G026082F03AtanArgument = q11EdgeS004G026082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G026082F03AtanArgument q11EdgeS004G026082F03AtanMagnitude q11EdgeS004G026082F03AtanPositive q11EdgeS004G026082F03AtanValue
    q11EdgeS004G026082F03AtanMagnitude_exact q11EdgeS004G026082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F03AtanArgument = N3.frac (32933193748708538201781) (5159727091150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5159727091150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5159727091149999999999 rfl
  have hInt7 : (0 : Int) * 5159727091150000000000 ≤ (32933193748708538201781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32933193748708538201781 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G026082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082F03AtanPositive.lo = N3.frac (44426463370349195686189100813635689051831303601625000930650130220184449004477015489350360814349227892538297223125520295383512666986222861568314942332181292492287950349) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_68d72805e097c93b
  have hBridge10 : q11EdgeS004G026082F03AtanPositive.hi = N3.frac (44426463370377862508972117402711053210241493169016687283035984924101604872916102964964030226689192200259860479494954863196311008735923253353692831170293598386911920627) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b0ac6517edfa694e
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1556234620704 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) ≤ (44426463370349195686189100813635689051831303601625000930650130220184449004477015489350360814349227892538297223125520295383512666986222861568314942332181292492287950349 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24377594717638762981454723271347796621372517054717609029743129329895016585419912185664644067770426200069189526785569979987819506253208095076731800931092214739657293824 rfl
  have hInt13 : (44426463370349195686189100813635689051831303601625000930650130220184449004477015489350360814349227892538297223125520295383512666986222861568314942332181292492287950349 : Int) * 1099511627776 < ((1556234620704 : Int)+1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7010611409366565157514930125088180218459090832859093088661050412588213319744449947888746202875778228701882819724198173656255061709635836088857703068907785260342706175 rfl
  have hBridge14 : (rdn q11EdgeS004G026082F03AtanPositive.lo) = N3.frac (1556234620704) 1099511627776 := root129_rdn_cert (1556234620704 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1556234620706 : Int)-1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) < (44426463370377862508972117402711053210241493169016687283035984924101604872916102964964030226689192200259860479494954863196311008735923253353692831170293598386911920627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24508893571954127144350014428467671329107221048555953652317521947183761296295910130366750877801203557406318848848762609190362670536145555582385098225933702531280535551 rfl
  have hInt17 : (44426463370377862508972117402711053210241493169016687283035984924101604872916102964964030226689192200259860479494954863196311008735923253353692831170293598386911920627 : Int) * 1099511627776 ≤ (1556234620706 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6879312555051200994619638967968305510724386839020748466086657795299468608868452003186639392845000871364753497661005544453711897426698375583204405774066297468719464448 rfl
  have hBridge18 : (rup q11EdgeS004G026082F03AtanPositive.hi) = N3.frac (1556234620706) 1099511627776 := root129_rup_cert (1556234620706 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G026082F03AtanValue.lo = N3.frac (48632331897) (34359738368) := rfl
  have hBridge20 : q11EdgeS004G026082F03AtanValue.hi = N3.frac (778117310353) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1556234620704 : Int) * 34359738368 = (48632331897 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G026082F03AtanPositive.lo) = q11EdgeS004G026082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1556234620706 : Int) * 549755813888 = (778117310353 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G026082F03AtanPositive.hi) = q11EdgeS004G026082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G026082F03 : EV := ⟨⟨((5622651283057 : Rat) / 1099511627776), ((5622651283065 : Rat) / 1099511627776)⟩, ⟨((3765371575947 : Rat) / 2199023255552), ((3765371575949 : Rat) / 2199023255552)⟩, ⟨((48632331897 : Rat) / 34359738368), ((778117310353 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G026082F03AtU_exact : edge q11EdgeS004G026082F03U q11EdgeS004G026082Y = q11EdgeS004G026082F03 := by
  refine q11Edge082_exact q11EdgeS004G026082F03U q11EdgeS004G026082Y q11EdgeS004G026082F03LogArgument q11EdgeS004G026082F03AtanArgument q11EdgeS004G026082F03LogValue q11EdgeS004G026082F03AtanValue q11EdgeS004G026082F03
    q11EdgeS004G026082F03LogArgument_exact q11EdgeS004G026082F03AtanArgument_exact q11EdgeS004G026082F03LogValue_exact q11EdgeS004G026082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082F03U = N3.frac (32933193748708538201781) (6015342333485144845000) := rfl
  have hBridge5 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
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
  have hInt17 : 0 < (6015342333485144845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6015342333485144844999 rfl
  have hInt18 : (0 : Int) * 6015342333485144845000 ≤ (32933193748708538201781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32933193748708538201781 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G026082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1203068466697028969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1203068466697028968 rfl
  have hInt22 : (0 : Int) * 1203068466697028969 ≤ (1031945418230000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1031945418230000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G026082F03LogValue.lo = N3.frac (3765371575947) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G026082F03LogValue.hi = N3.frac (3765371575949) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3765371575947 : Int) * (2199023255552 : Int) = (3765371575947 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F03LogValue.lo) = N3.frac (3765371575947) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3765371575949 : Int) * (2199023255552 : Int) = (3765371575949 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F03LogValue.hi) = N3.frac (3765371575949) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G026082F03AtanValue.lo = N3.frac (48632331897) (34359738368) := rfl
  have hBridge37 : q11EdgeS004G026082F03AtanValue.hi = N3.frac (778117310353) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3765371575947 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1566348320395 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F03LogValue.lo) - (1 : Rat)) = N3.frac (1566348320395) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2645575536288053535856434085888000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32933193748708538201781 : Int) * (1566348320395 : Int) * (2645575536288053535856434085888000 : Int) = (10316970542706546502551072589524699 : Int) * 6015342333485144845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F03LogValue.lo) - (1 : Rat))) = N3.frac (10316970542706546502551072589524699) (2645575536288053535856434085888000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (322946232457037785138724864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1031945418230000000 : Int) * (48632331897 : Int) * (322946232457037785138724864 : Int) = (392077438116795580330546875 : Int) * 1203068466697028969 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS004G026082Y * q11EdgeS004G026082F03AtanValue.lo) = N3.frac (392077438116795580330546875) (322946232457037785138724864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2645575536288053535856434085888000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (322946232457037785138724864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2645575536288053535856434085888000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((10316970542706546502551072589524699 : Int) * 322946232457037785138724864 + (392077438116795580330546875 : Int) * 2645575536288053535856434085888000) * (2645575536288053535856434085888000 : Int) = (13528868915759335896618912589524699 : Int) * 2645575536288053535856434085888000 * 322946232457037785138724864 := rfl
  have hBridge57 : ((q11EdgeS004G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F03AtanValue.lo)) = N3.frac (13528868915759335896618912589524699) (2645575536288053535856434085888000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3765371575949 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1566348320397 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F03LogValue.hi) - (1 : Rat)) = N3.frac (1566348320397) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13227877681440267679282170429440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (32933193748708538201781 : Int) * (1566348320397 : Int) * (13227877681440267679282170429440000 : Int) = (51584852713598598900252780024027057 : Int) * 6015342333485144845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F03LogValue.hi) - (1 : Rat))) = N3.frac (51584852713598598900252780024027057) (13227877681440267679282170429440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5167139719312604562219597824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1031945418230000000 : Int) * (778117310353 : Int) * (5167139719312604562219597824 : Int) = (6273239009876791358868671875 : Int) * 1203068466697028969 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G026082Y * q11EdgeS004G026082F03AtanValue.hi) = N3.frac (6273239009876791358868671875) (5167139719312604562219597824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13227877681440267679282170429440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5167139719312604562219597824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13227877681440267679282170429440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((51584852713598598900252780024027057 : Int) * 5167139719312604562219597824 + (6273239009876791358868671875 : Int) * 13227877681440267679282170429440000) * (13227877681440267679282170429440000 : Int) = (67644344578883184778956580024027057 : Int) * 13227877681440267679282170429440000 * 5167139719312604562219597824 := rfl
  have hBridge77 : ((q11EdgeS004G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F03AtanValue.hi)) = N3.frac (67644344578883184778956580024027057) (13227877681440267679282170429440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2645575536288053535856434085888000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5622651283057 : Int) * 2645575536288053535856434085888000 ≤ (13528868915759335896618912589524699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 440554235924367688448986446823424 rfl
  have hInt80 : (13528868915759335896618912589524699 : Int) * 1099511627776 < ((5622651283057 : Int)+1) * 2645575536288053535856434085888000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2205021300363685847407447639064575 rfl
  have hBridge81 : (rdn ((q11EdgeS004G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F03AtanValue.lo))) = N3.frac (5622651283057) 1099511627776 := root129_rdn_cert (5622651283057 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13227877681440267679282170429440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5622651283065 : Int)-1) * 13227877681440267679282170429440000 < (67644344578883184778956580024027057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4721206074030837454458753732575231 rfl
  have hInt84 : (67644344578883184778956580024027057 : Int) * 1099511627776 ≤ (5622651283065 : Int) * 13227877681440267679282170429440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8506671607409430224823416696864768 rfl
  have hBridge85 : (rup ((q11EdgeS004G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F03AtanValue.hi))) = N3.frac (5622651283065) 1099511627776 := root129_rup_cert (5622651283065 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G026082F03.g.lo = N3.frac (5622651283057) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5622651283057 : Int) * 1099511627776 = (5622651283057 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F03AtanValue.lo))) = q11EdgeS004G026082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G026082F03.g.hi = N3.frac (5622651283065) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5622651283065 : Int) * 1099511627776 = (5622651283065 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082F03AtanValue.hi))) = q11EdgeS004G026082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G026082F03.l.lo = N3.frac (3765371575947) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3765371575947 : Int) * 2199023255552 = (3765371575947 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F03LogValue.lo) = q11EdgeS004G026082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G026082F03.l.hi = N3.frac (3765371575949) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3765371575949 : Int) * 2199023255552 = (3765371575949 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082F03LogValue.hi) = q11EdgeS004G026082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G026082F03.a.lo = N3.frac (48632331897) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (48632331897 : Int) * 34359738368 = (48632331897 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS004G026082F03AtanValue.lo = q11EdgeS004G026082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G026082F03.a.hi = N3.frac (778117310353) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (778117310353 : Int) * 549755813888 = (778117310353 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G026082F03AtanValue.hi = q11EdgeS004G026082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G026082F03_exact : edge (q11EdgeS004G026082X + frequencyEdge 3) q11EdgeS004G026082Y = q11EdgeS004G026082F03 := by
  rw [q11EdgeS004G026082F03U_exact]
  exact q11EdgeS004G026082F03AtU_exact

end Li2Lean.P0.Q11Data
end
