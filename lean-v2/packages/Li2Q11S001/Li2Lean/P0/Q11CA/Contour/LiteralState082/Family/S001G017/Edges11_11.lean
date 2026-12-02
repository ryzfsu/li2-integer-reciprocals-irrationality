/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G017.Coordinates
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
def q11EdgeS001G017082F02U : Rat := ((6138720313474279682789 : Rat) / 1252434383128044805000)
def q11EdgeS001G017082F02LogArgument : Rat := ((37699844772763983317160627803420434462818521 : Rat) / 1568591884041326121709456102087488025000000)
def q11EdgeS001G017082F02AtanArgument : Rat := ((6138720313474279682789 : Rat) / 126323733725000000000)
theorem q11EdgeS001G017082F02U_exact : q11EdgeS001G017082X + frequencyEdge 2 = q11EdgeS001G017082F02U := by
  have hBridge1 : q11EdgeS001G017082X = N3.frac (3007634355654167670289) (1252434383128044805000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007634355654167670289 : Int) * 2 + (5 : Int) * 1252434383128044805000) * (1252434383128044805000 : Int) = (6138720313474279682789 : Int) * 1252434383128044805000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G017082X + frequencyEdge 2) = N3.frac (6138720313474279682789) (1252434383128044805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G017082F02U = N3.frac (6138720313474279682789) (1252434383128044805000) := rfl
  have hInt9 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6138720313474279682789 : Int) * 1252434383128044805000 = (6138720313474279682789 : Int) * 1252434383128044805000 := rfl
  have hBridge12 : (q11EdgeS001G017082X + frequencyEdge 2) = q11EdgeS001G017082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G017082F02LogArgument_exact : q11EdgeS001G017082F02U ^ 2 + q11EdgeS001G017082Y ^ 2 = q11EdgeS001G017082F02LogArgument := by
  have hBridge1 : q11EdgeS001G017082F02U = N3.frac (6138720313474279682789) (1252434383128044805000) := rfl
  have hInt2 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6138720313474279682789 : Int) * (6138720313474279682789 : Int) * (1568591884041326121709456102087488025000000 : Int) = (37683887087061758614785002803420434462818521 : Int) * 1252434383128044805000 * 1252434383128044805000 := rfl
  have hBridge6 : (q11EdgeS001G017082F02U * q11EdgeS001G017082F02U) = N3.frac (37683887087061758614785002803420434462818521) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F02U ^ 2) = (q11EdgeS001G017082F02U * q11EdgeS001G017082F02U) := pow_two q11EdgeS001G017082F02U
  have hBridge8 : (q11EdgeS001G017082F02U ^ 2) = N3.frac (37683887087061758614785002803420434462818521) (1568591884041326121709456102087488025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
  have hInt10 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62743675361653044868378244083499521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25264746745000000 : Int) * (25264746745000000 : Int) * (62743675361653044868378244083499521 : Int) = (638307428088988095025000000000000 : Int) * 250486876625608961 * 250486876625608961 := rfl
  have hBridge14 : (q11EdgeS001G017082Y * q11EdgeS001G017082Y) = N3.frac (638307428088988095025000000000000) (62743675361653044868378244083499521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G017082Y ^ 2) = (q11EdgeS001G017082Y * q11EdgeS001G017082Y) := pow_two q11EdgeS001G017082Y
  have hBridge16 : (q11EdgeS001G017082Y ^ 2) = N3.frac (638307428088988095025000000000000) (62743675361653044868378244083499521) := hBridge15.trans hBridge14
  have hInt17 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62743675361653044868378244083499521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((37683887087061758614785002803420434462818521 : Int) * 62743675361653044868378244083499521 + (638307428088988095025000000000000 : Int) * 1568591884041326121709456102087488025000000) * (1568591884041326121709456102087488025000000 : Int) = (37699844772763983317160627803420434462818521 : Int) * 1568591884041326121709456102087488025000000 * 62743675361653044868378244083499521 := rfl
  have hBridge21 : ((q11EdgeS001G017082F02U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = N3.frac (37699844772763983317160627803420434462818521) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G017082F02LogArgument = N3.frac (37699844772763983317160627803420434462818521) (1568591884041326121709456102087488025000000) := rfl
  have hInt23 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37699844772763983317160627803420434462818521 : Int) * 1568591884041326121709456102087488025000000 = (37699844772763983317160627803420434462818521 : Int) * 1568591884041326121709456102087488025000000 := rfl
  have hBridge26 : ((q11EdgeS001G017082F02U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = q11EdgeS001G017082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G017082F02AtanArgument_exact : q11EdgeS001G017082F02U / q11EdgeS001G017082Y = q11EdgeS001G017082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G017082F02U = N3.frac (6138720313474279682789) (1252434383128044805000) := rfl
  have hBridge2 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25264746745000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6138720313474279682789 : Int) * 250486876625608961 * (126323733725000000000 : Int) = (6138720313474279682789 : Int) * 1252434383128044805000 * (25264746745000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G017082F02U / q11EdgeS001G017082Y) = N3.frac (6138720313474279682789) (126323733725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G017082F02AtanArgument = N3.frac (6138720313474279682789) (126323733725000000000) := rfl
  have hInt10 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6138720313474279682789 : Int) * 126323733725000000000 = (6138720313474279682789 : Int) * 126323733725000000000 := rfl
  have hBridge13 : (q11EdgeS001G017082F02U / q11EdgeS001G017082Y) = q11EdgeS001G017082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G017082F02LogK : Int := 5
def q11EdgeS001G017082F02LogDown : Rat := ((825808686175 : Rat) / 1099511627776)
def q11EdgeS001G017082F02LogUp : Rat := ((25806521443 : Rat) / 34359738368)
def q11EdgeS001G017082F02LogY : Rat := ((-273702941601 : Rat) / 1925320313951)
theorem q11EdgeS001G017082F02LogK_exact : logRed q11EdgeS001G017082F02LogArgument = q11EdgeS001G017082F02LogK := by
  have hBridge1 : q11EdgeS001G017082F02LogArgument = N3.frac (37699844772763983317160627803420434462818521) (1568591884041326121709456102087488025000000) := rfl
  have hInt2 : (1568591884041326121709456102087488025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (331078701496103002848213250149576697923881 : Int) * 37699844772763983317160627803420434462818521 + (-7957210400587859556608859553428869062314735 : Int) * 1568591884041326121709456102087488025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G017082F02LogArgument.num = (37699844772763983317160627803420434462818521 : Int) ∧ q11EdgeS001G017082F02LogArgument.den = (1568591884041326121709456102087488025000000 : Nat) := N3.canonical hInt2 (331078701496103002848213250149576697923881) (-7957210400587859556608859553428869062314735) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37699844772763983317160627803420434462818521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37699844772763983317160627803420434462818521 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37699844772763983317160627803420434462818521 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1568591884041326121709456102087488025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1568591884041326121709456102087488025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1568591884041326121709456102087488025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25097470144661217947351297633399808400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37699844772763983317160627803420434462818521 : Int) * 1 * (25097470144661217947351297633399808400000000 : Int) = (37699844772763983317160627803420434462818521 : Int) * 1568591884041326121709456102087488025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G017082F02LogArgument / pow2z (4 : Int)) = N3.frac (37699844772763983317160627803420434462818521) (25097470144661217947351297633399808400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25097470144661217947351297633399808400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25097470144661217947351297633399808399999999 rfl
  have hInt41 : (4 : Int) * 25097470144661217947351297633399808400000000 < (37699844772763983317160627803420434462818521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12709653739647078162076692876662069788455562 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G017082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G017082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G017082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37699844772763983317160627803420434462818521 : Int) - (Nat.log2 1568591884041326121709456102087488025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G017082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G017082F02LogDown_exact : rdn (q11EdgeS001G017082F02LogArgument / pow2z q11EdgeS001G017082F02LogK) = q11EdgeS001G017082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G017082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G017082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F02LogArgument = N3.frac (37699844772763983317160627803420434462818521) (1568591884041326121709456102087488025000000) := rfl
  have hInt10 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50194940289322435894702595266799616800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37699844772763983317160627803420434462818521 : Int) * 1 * (50194940289322435894702595266799616800000000 : Int) = (37699844772763983317160627803420434462818521 : Int) * 1568591884041326121709456102087488025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F02LogArgument / pow2z q11EdgeS001G017082F02LogK) = N3.frac (37699844772763983317160627803420434462818521) (50194940289322435894702595266799616800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50194940289322435894702595266799616800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (825808686175 : Int) * 50194940289322435894702595266799616800000000 ≤ (37699844772763983317160627803420434462818521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46316960561979110958320090113262433590839296 rfl
  have hInt18 : (37699844772763983317160627803420434462818521 : Int) * 1099511627776 < ((825808686175 : Int)+1) * 50194940289322435894702595266799616800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3877979727343324936382505153537183209160703 rfl
  have hBridge19 : (rdn (q11EdgeS001G017082F02LogArgument / pow2z q11EdgeS001G017082F02LogK)) = N3.frac (825808686175) 1099511627776 := root129_rdn_cert (825808686175 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082F02LogDown = N3.frac (825808686175) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825808686175 : Int) * 1099511627776 = (825808686175 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G017082F02LogArgument / pow2z q11EdgeS001G017082F02LogK)) = q11EdgeS001G017082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082F02LogUp_exact : rup (q11EdgeS001G017082F02LogArgument / pow2z q11EdgeS001G017082F02LogK) = q11EdgeS001G017082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G017082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G017082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F02LogArgument = N3.frac (37699844772763983317160627803420434462818521) (1568591884041326121709456102087488025000000) := rfl
  have hInt10 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50194940289322435894702595266799616800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37699844772763983317160627803420434462818521 : Int) * 1 * (50194940289322435894702595266799616800000000 : Int) = (37699844772763983317160627803420434462818521 : Int) * 1568591884041326121709456102087488025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F02LogArgument / pow2z q11EdgeS001G017082F02LogK) = N3.frac (37699844772763983317160627803420434462818521) (50194940289322435894702595266799616800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50194940289322435894702595266799616800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((825808686176 : Int)-1) * 50194940289322435894702595266799616800000000 < (37699844772763983317160627803420434462818521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46316960561979110958320090113262433590839295 rfl
  have hInt18 : (37699844772763983317160627803420434462818521 : Int) * 1099511627776 ≤ (825808686176 : Int) * 50194940289322435894702595266799616800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3877979727343324936382505153537183209160704 rfl
  have hBridge19 : (rup (q11EdgeS001G017082F02LogArgument / pow2z q11EdgeS001G017082F02LogK)) = N3.frac (825808686176) 1099511627776 := root129_rup_cert (825808686176 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082F02LogUp = N3.frac (25806521443) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825808686176 : Int) * 34359738368 = (25806521443 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G017082F02LogArgument / pow2z q11EdgeS001G017082F02LogK)) = q11EdgeS001G017082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082F02LogY_exact : logCoordinate q11EdgeS001G017082F02LogDown = q11EdgeS001G017082F02LogY := by
  have hBridge1 : q11EdgeS001G017082F02LogDown = N3.frac (825808686175) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((825808686175 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-273702941601 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G017082F02LogDown - (1 : Rat)) = N3.frac (-273702941601) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((825808686175 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1925320313951 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G017082F02LogDown + (1 : Rat)) = N3.frac (1925320313951) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-273702941601 : Int) * 1099511627776 * (1925320313951 : Int) = (-273702941601 : Int) * 1099511627776 * (1925320313951 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G017082F02LogDown - (1 : Rat)) / (q11EdgeS001G017082F02LogDown + (1 : Rat))) = N3.frac (-273702941601) (1925320313951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G017082F02LogDown = ((q11EdgeS001G017082F02LogDown - (1 : Rat)) / (q11EdgeS001G017082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G017082F02LogDown = N3.frac (-273702941601) (1925320313951) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G017082F02LogY = N3.frac (-273702941601) (1925320313951) := rfl
  have hInt23 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-273702941601 : Int) * 1925320313951 = (-273702941601 : Int) * 1925320313951 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G017082F02LogDown = q11EdgeS001G017082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G017082F02LogH0 : Rat := ((271295262518162791588771887603843470321107627969779278060867486470344563621090997288621017206345312964994590125159703989580812 : Rat) / 269457738304480416834673652289996659710033295902718415436875422659028561150493666434690022085743304786329765733175860484520385)
def q11EdgeS001G017082F02LogH1 : Rat := ((73586033765832182522663750349257647102593142123641646573173286007761541802553054864467111537880882081 : Rat) / 218075023921603456183690541529961219840607955095079703138068998504195727787254213656018415993073249155)
def q11EdgeS001G017082F02LogH2 : Rat := ((3979529769391258915366975062256506639028842547817063484816503042355553012832 : Rat) / 19610049409954032895176391562635135287784379315941860805734420647232885912385)
def q11EdgeS001G017082F02LogH3 : Rat := ((153563885759609632631413919374369861003713431538871 : Rat) / 1058041487591214957588304373886519311072105085801677)
def q11EdgeS001G017082F02LogH4 : Rat := ((41449661126605513005523220 : Rat) / 366978972819925343317809699)
def q11EdgeS001G017082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082F02LogP1 : Rat := ((74913300241040416443201 : Rat) / 3706858311312377205230401)
def q11EdgeS001G017082F02LogP2 : Rat := ((5612002553004266116369381305711763019659126401 : Rat) / 13740798540145648799848108751772978065871494620801)
def q11EdgeS001G017082F02LogP3 : Rat := ((420413632206693921311869870527600843253042732240844387969567296049601 : Rat) / 50935193272607877649808809253597753994245141080368469625284209473332171201)
def q11EdgeS001G017082F02LogP4 : Rat := ((31494572654926400720912744157118652200049251340545482664982121158476944565591176850495212801 : Rat) / 188809544520868793232632503489143913281911649432969439946380085285017946136150834334215078781881601)
def q11EdgeS001G017082F02LogP5 : Rat := ((2359362377261762843570062851253020205100647991288016443854274188850508470529927232811379887512664370877894024616001 : Rat) / 699890229362286796973178317636354960285800768578489390745130967945528730261022510219974083339592999445012378527729507752001)
def q11EdgeS001G017082F02LogP6 : Rat := ((176747622145225308384813211067034307376035910397811883873828548419929865996596896090560350221120616944209141184552090448108630900252259201 : Rat) / 2594393913717918797141851181597504403420759540739059318389124333196727182300186268518748266197446232053413898623117154430468289383074311852773782401)
theorem q11EdgeS001G017082F02LogH6_exact : hsum (q11EdgeS001G017082F02LogY ^ 2) 6 0 = q11EdgeS001G017082F02LogH6 := by
  have hBridge1 : q11EdgeS001G017082F02LogY = N3.frac (-273702941601) (1925320313951) := rfl
  have hInt2 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273702941601 : Int) * (-273702941601 : Int) * (3706858311312377205230401 : Int) = (74913300241040416443201 : Int) * 1925320313951 * 1925320313951 := rfl
  have hBridge6 : (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) = N3.frac (74913300241040416443201) (3706858311312377205230401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F02LogY ^ 2) = (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) := pow_two q11EdgeS001G017082F02LogY
  have hBridge8 : (q11EdgeS001G017082F02LogY ^ 2) = N3.frac (74913300241040416443201) (3706858311312377205230401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G017082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G017082F02LogH5_exact : hsum (q11EdgeS001G017082F02LogY ^ 2) 5 1 = q11EdgeS001G017082F02LogH5 := by
  have hBridge1 : q11EdgeS001G017082F02LogY = N3.frac (-273702941601) (1925320313951) := rfl
  have hInt2 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273702941601 : Int) * (-273702941601 : Int) * (3706858311312377205230401 : Int) = (74913300241040416443201 : Int) * 1925320313951 * 1925320313951 := rfl
  have hBridge6 : (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) = N3.frac (74913300241040416443201) (3706858311312377205230401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F02LogY ^ 2) = (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) := pow_two q11EdgeS001G017082F02LogY
  have hBridge8 : (q11EdgeS001G017082F02LogY ^ 2) = N3.frac (74913300241040416443201) (3706858311312377205230401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74913300241040416443201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3706858311312377205230401 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G017082F02LogY ^ 2) * q11EdgeS001G017082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082F02LogY ^ 2) * q11EdgeS001G017082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082F02LogY ^ 2) * q11EdgeS001G017082F02LogH6)) = q11EdgeS001G017082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F02LogY ^ 2) 5 0 q11EdgeS001G017082F02LogH6 q11EdgeS001G017082F02LogH5 q11EdgeS001G017082F02LogH6_exact hBridge32
theorem q11EdgeS001G017082F02LogH4_exact : hsum (q11EdgeS001G017082F02LogY ^ 2) 4 2 = q11EdgeS001G017082F02LogH4 := by
  have hBridge1 : q11EdgeS001G017082F02LogY = N3.frac (-273702941601) (1925320313951) := rfl
  have hInt2 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273702941601 : Int) * (-273702941601 : Int) * (3706858311312377205230401 : Int) = (74913300241040416443201 : Int) * 1925320313951 * 1925320313951 := rfl
  have hBridge6 : (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) = N3.frac (74913300241040416443201) (3706858311312377205230401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F02LogY ^ 2) = (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) := pow_two q11EdgeS001G017082F02LogY
  have hBridge8 : (q11EdgeS001G017082F02LogY ^ 2) = N3.frac (74913300241040416443201) (3706858311312377205230401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F02LogH4 = N3.frac (41449661126605513005523220) (366978972819925343317809699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40775441424436149257534411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74913300241040416443201 : Int) * (1 : Int) * (40775441424436149257534411 : Int) = (74913300241040416443201 : Int) * 3706858311312377205230401 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G017082F02LogY ^ 2) * q11EdgeS001G017082F02LogH5) = N3.frac (74913300241040416443201) (40775441424436149257534411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40775441424436149257534411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (366978972819925343317809699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40775441424436149257534411 + (74913300241040416443201 : Int) * 9) * (366978972819925343317809699 : Int) = (41449661126605513005523220 : Int) * 9 * 40775441424436149257534411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082F02LogY ^ 2) * q11EdgeS001G017082F02LogH5)) = N3.frac (41449661126605513005523220) (366978972819925343317809699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (366978972819925343317809699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366978972819925343317809699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41449661126605513005523220 : Int) * 366978972819925343317809699 = (41449661126605513005523220 : Int) * 366978972819925343317809699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082F02LogY ^ 2) * q11EdgeS001G017082F02LogH5)) = q11EdgeS001G017082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F02LogY ^ 2) 4 1 q11EdgeS001G017082F02LogH5 q11EdgeS001G017082F02LogH4 q11EdgeS001G017082F02LogH5_exact hBridge32
theorem q11EdgeS001G017082F02LogH3_exact : hsum (q11EdgeS001G017082F02LogY ^ 2) 3 3 = q11EdgeS001G017082F02LogH3 := by
  have hBridge1 : q11EdgeS001G017082F02LogY = N3.frac (-273702941601) (1925320313951) := rfl
  have hInt2 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273702941601 : Int) * (-273702941601 : Int) * (3706858311312377205230401 : Int) = (74913300241040416443201 : Int) * 1925320313951 * 1925320313951 := rfl
  have hBridge6 : (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) = N3.frac (74913300241040416443201) (3706858311312377205230401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F02LogY ^ 2) = (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) := pow_two q11EdgeS001G017082F02LogY
  have hBridge8 : (q11EdgeS001G017082F02LogY ^ 2) = N3.frac (74913300241040416443201) (3706858311312377205230401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F02LogH3 = N3.frac (153563885759609632631413919374369861003713431538871) (1058041487591214957588304373886519311072105085801677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F02LogH4 = N3.frac (41449661126605513005523220) (366978972819925343317809699) := rfl
  have hInt19 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (366978972819925343317809699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (151148783941602136798329196269502758724586440828811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74913300241040416443201 : Int) * (41449661126605513005523220 : Int) * (151148783941602136798329196269502758724586440828811 : Int) = (345014545429642261869246157838157468446712958580 : Int) * 3706858311312377205230401 * 366978972819925343317809699 := rfl
  have hBridge23 : ((q11EdgeS001G017082F02LogY ^ 2) * q11EdgeS001G017082F02LogH4) = N3.frac (345014545429642261869246157838157468446712958580) (151148783941602136798329196269502758724586440828811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (151148783941602136798329196269502758724586440828811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1058041487591214957588304373886519311072105085801677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 151148783941602136798329196269502758724586440828811 + (345014545429642261869246157838157468446712958580 : Int) * 7) * (1058041487591214957588304373886519311072105085801677 : Int) = (153563885759609632631413919374369861003713431538871 : Int) * 7 * 151148783941602136798329196269502758724586440828811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082F02LogY ^ 2) * q11EdgeS001G017082F02LogH4)) = N3.frac (153563885759609632631413919374369861003713431538871) (1058041487591214957588304373886519311072105085801677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1058041487591214957588304373886519311072105085801677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1058041487591214957588304373886519311072105085801677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153563885759609632631413919374369861003713431538871 : Int) * 1058041487591214957588304373886519311072105085801677 = (153563885759609632631413919374369861003713431538871 : Int) * 1058041487591214957588304373886519311072105085801677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082F02LogY ^ 2) * q11EdgeS001G017082F02LogH4)) = q11EdgeS001G017082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F02LogY ^ 2) 3 2 q11EdgeS001G017082F02LogH4 q11EdgeS001G017082F02LogH3 q11EdgeS001G017082F02LogH4_exact hBridge32
theorem q11EdgeS001G017082F02LogH2_exact : hsum (q11EdgeS001G017082F02LogY ^ 2) 2 4 = q11EdgeS001G017082F02LogH2 := by
  have hBridge1 : q11EdgeS001G017082F02LogY = N3.frac (-273702941601) (1925320313951) := rfl
  have hInt2 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273702941601 : Int) * (-273702941601 : Int) * (3706858311312377205230401 : Int) = (74913300241040416443201 : Int) * 1925320313951 * 1925320313951 := rfl
  have hBridge6 : (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) = N3.frac (74913300241040416443201) (3706858311312377205230401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F02LogY ^ 2) = (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) := pow_two q11EdgeS001G017082F02LogY
  have hBridge8 : (q11EdgeS001G017082F02LogY ^ 2) = N3.frac (74913300241040416443201) (3706858311312377205230401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F02LogH2 = N3.frac (3979529769391258915366975062256506639028842547817063484816503042355553012832) (19610049409954032895176391562635135287784379315941860805734420647232885912385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F02LogH3 = N3.frac (153563885759609632631413919374369861003713431538871) (1058041487591214957588304373886519311072105085801677) := rfl
  have hInt19 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1058041487591214957588304373886519311072105085801677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3922009881990806579035278312527027057556875863188372161146884129446577182477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74913300241040416443201 : Int) * (153563885759609632631413919374369861003713431538871 : Int) * (3922009881990806579035278312527027057556875863188372161146884129446577182477 : Int) = (11503977480090467266339349945895916294393336925738264733923782581795166071 : Int) * 3706858311312377205230401 * 1058041487591214957588304373886519311072105085801677 := rfl
  have hBridge23 : ((q11EdgeS001G017082F02LogY ^ 2) * q11EdgeS001G017082F02LogH3) = N3.frac (11503977480090467266339349945895916294393336925738264733923782581795166071) (3922009881990806579035278312527027057556875863188372161146884129446577182477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3922009881990806579035278312527027057556875863188372161146884129446577182477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19610049409954032895176391562635135287784379315941860805734420647232885912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3922009881990806579035278312527027057556875863188372161146884129446577182477 + (11503977480090467266339349945895916294393336925738264733923782581795166071 : Int) * 5) * (19610049409954032895176391562635135287784379315941860805734420647232885912385 : Int) = (3979529769391258915366975062256506639028842547817063484816503042355553012832 : Int) * 5 * 3922009881990806579035278312527027057556875863188372161146884129446577182477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082F02LogY ^ 2) * q11EdgeS001G017082F02LogH3)) = N3.frac (3979529769391258915366975062256506639028842547817063484816503042355553012832) (19610049409954032895176391562635135287784379315941860805734420647232885912385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19610049409954032895176391562635135287784379315941860805734420647232885912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19610049409954032895176391562635135287784379315941860805734420647232885912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3979529769391258915366975062256506639028842547817063484816503042355553012832 : Int) * 19610049409954032895176391562635135287784379315941860805734420647232885912385 = (3979529769391258915366975062256506639028842547817063484816503042355553012832 : Int) * 19610049409954032895176391562635135287784379315941860805734420647232885912385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082F02LogY ^ 2) * q11EdgeS001G017082F02LogH3)) = q11EdgeS001G017082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F02LogY ^ 2) 2 3 q11EdgeS001G017082F02LogH3 q11EdgeS001G017082F02LogH2 q11EdgeS001G017082F02LogH3_exact hBridge32
theorem q11EdgeS001G017082F02LogH1_exact : hsum (q11EdgeS001G017082F02LogY ^ 2) 1 5 = q11EdgeS001G017082F02LogH1 := by
  have hBridge1 : q11EdgeS001G017082F02LogY = N3.frac (-273702941601) (1925320313951) := rfl
  have hInt2 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273702941601 : Int) * (-273702941601 : Int) * (3706858311312377205230401 : Int) = (74913300241040416443201 : Int) * 1925320313951 * 1925320313951 := rfl
  have hBridge6 : (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) = N3.frac (74913300241040416443201) (3706858311312377205230401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F02LogY ^ 2) = (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) := pow_two q11EdgeS001G017082F02LogY
  have hBridge8 : (q11EdgeS001G017082F02LogY ^ 2) = N3.frac (74913300241040416443201) (3706858311312377205230401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F02LogH1 = N3.frac (73586033765832182522663750349257647102593142123641646573173286007761541802553054864467111537880882081) (218075023921603456183690541529961219840607955095079703138068998504195727787254213656018415993073249155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F02LogH2 = N3.frac (3979529769391258915366975062256506639028842547817063484816503042355553012832) (19610049409954032895176391562635135287784379315941860805734420647232885912385) := rfl
  have hInt19 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19610049409954032895176391562635135287784379315941860805734420647232885912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72691674640534485394563513843320406613535985031693234379356332834731909262418071218672805331024416385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74913300241040416443201 : Int) * (3979529769391258915366975062256506639028842547817063484816503042355553012832 : Int) * (72691674640534485394563513843320406613535985031693234379356332834731909262418071218672805331024416385 : Int) = (298119708432565709366745501979080163019052363982804064605651057676544180044994548598102068952155232 : Int) * 3706858311312377205230401 * 19610049409954032895176391562635135287784379315941860805734420647232885912385 := rfl
  have hBridge23 : ((q11EdgeS001G017082F02LogY ^ 2) * q11EdgeS001G017082F02LogH2) = N3.frac (298119708432565709366745501979080163019052363982804064605651057676544180044994548598102068952155232) (72691674640534485394563513843320406613535985031693234379356332834731909262418071218672805331024416385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72691674640534485394563513843320406613535985031693234379356332834731909262418071218672805331024416385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (218075023921603456183690541529961219840607955095079703138068998504195727787254213656018415993073249155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72691674640534485394563513843320406613535985031693234379356332834731909262418071218672805331024416385 + (298119708432565709366745501979080163019052363982804064605651057676544180044994548598102068952155232 : Int) * 3) * (218075023921603456183690541529961219840607955095079703138068998504195727787254213656018415993073249155 : Int) = (73586033765832182522663750349257647102593142123641646573173286007761541802553054864467111537880882081 : Int) * 3 * 72691674640534485394563513843320406613535985031693234379356332834731909262418071218672805331024416385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082F02LogY ^ 2) * q11EdgeS001G017082F02LogH2)) = N3.frac (73586033765832182522663750349257647102593142123641646573173286007761541802553054864467111537880882081) (218075023921603456183690541529961219840607955095079703138068998504195727787254213656018415993073249155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (218075023921603456183690541529961219840607955095079703138068998504195727787254213656018415993073249155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (218075023921603456183690541529961219840607955095079703138068998504195727787254213656018415993073249155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73586033765832182522663750349257647102593142123641646573173286007761541802553054864467111537880882081 : Int) * 218075023921603456183690541529961219840607955095079703138068998504195727787254213656018415993073249155 = (73586033765832182522663750349257647102593142123641646573173286007761541802553054864467111537880882081 : Int) * 218075023921603456183690541529961219840607955095079703138068998504195727787254213656018415993073249155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082F02LogY ^ 2) * q11EdgeS001G017082F02LogH2)) = q11EdgeS001G017082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F02LogY ^ 2) 1 4 q11EdgeS001G017082F02LogH2 q11EdgeS001G017082F02LogH1 q11EdgeS001G017082F02LogH2_exact hBridge32
theorem q11EdgeS001G017082F02LogH0_exact : hsum (q11EdgeS001G017082F02LogY ^ 2) 0 6 = q11EdgeS001G017082F02LogH0 := by
  have hBridge1 : q11EdgeS001G017082F02LogY = N3.frac (-273702941601) (1925320313951) := rfl
  have hInt2 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273702941601 : Int) * (-273702941601 : Int) * (3706858311312377205230401 : Int) = (74913300241040416443201 : Int) * 1925320313951 * 1925320313951 := rfl
  have hBridge6 : (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) = N3.frac (74913300241040416443201) (3706858311312377205230401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F02LogY ^ 2) = (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) := pow_two q11EdgeS001G017082F02LogY
  have hBridge8 : (q11EdgeS001G017082F02LogY ^ 2) = N3.frac (74913300241040416443201) (3706858311312377205230401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082F02LogH0 = N3.frac (271295262518162791588771887603843470321107627969779278060867486470344563621090997288621017206345312964994590125159703989580812) (269457738304480416834673652289996659710033295902718415436875422659028561150493666434690022085743304786329765733175860484520385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082F02LogH1 = N3.frac (73586033765832182522663750349257647102593142123641646573173286007761541802553054864467111537880882081) (218075023921603456183690541529961219840607955095079703138068998504195727787254213656018415993073249155) := rfl
  have hInt19 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (218075023921603456183690541529961219840607955095079703138068998504195727787254213656018415993073249155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (269457738304480416834673652289996659710033295902718415436875422659028561150493666434690022085743304786329765733175860484520385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74913300241040416443201 : Int) * (73586033765832182522663750349257647102593142123641646573173286007761541802553054864467111537880882081 : Int) * (269457738304480416834673652289996659710033295902718415436875422659028561150493666434690022085743304786329765733175860484520385 : Int) = (1837524213682374754098235313846810611074332067060862623992063811316002470597330853930995120602008178664824391983843505060427 : Int) * 3706858311312377205230401 * 218075023921603456183690541529961219840607955095079703138068998504195727787254213656018415993073249155 := rfl
  have hBridge23 : ((q11EdgeS001G017082F02LogY ^ 2) * q11EdgeS001G017082F02LogH1) = N3.frac (1837524213682374754098235313846810611074332067060862623992063811316002470597330853930995120602008178664824391983843505060427) (269457738304480416834673652289996659710033295902718415436875422659028561150493666434690022085743304786329765733175860484520385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (269457738304480416834673652289996659710033295902718415436875422659028561150493666434690022085743304786329765733175860484520385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (269457738304480416834673652289996659710033295902718415436875422659028561150493666434690022085743304786329765733175860484520385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 269457738304480416834673652289996659710033295902718415436875422659028561150493666434690022085743304786329765733175860484520385 + (1837524213682374754098235313846810611074332067060862623992063811316002470597330853930995120602008178664824391983843505060427 : Int) * 1) * (269457738304480416834673652289996659710033295902718415436875422659028561150493666434690022085743304786329765733175860484520385 : Int) = (271295262518162791588771887603843470321107627969779278060867486470344563621090997288621017206345312964994590125159703989580812 : Int) * 1 * 269457738304480416834673652289996659710033295902718415436875422659028561150493666434690022085743304786329765733175860484520385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082F02LogY ^ 2) * q11EdgeS001G017082F02LogH1)) = N3.frac (271295262518162791588771887603843470321107627969779278060867486470344563621090997288621017206345312964994590125159703989580812) (269457738304480416834673652289996659710033295902718415436875422659028561150493666434690022085743304786329765733175860484520385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (269457738304480416834673652289996659710033295902718415436875422659028561150493666434690022085743304786329765733175860484520385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (269457738304480416834673652289996659710033295902718415436875422659028561150493666434690022085743304786329765733175860484520385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (271295262518162791588771887603843470321107627969779278060867486470344563621090997288621017206345312964994590125159703989580812 : Int) * 269457738304480416834673652289996659710033295902718415436875422659028561150493666434690022085743304786329765733175860484520385 = (271295262518162791588771887603843470321107627969779278060867486470344563621090997288621017206345312964994590125159703989580812 : Int) * 269457738304480416834673652289996659710033295902718415436875422659028561150493666434690022085743304786329765733175860484520385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082F02LogY ^ 2) * q11EdgeS001G017082F02LogH1)) = q11EdgeS001G017082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082F02LogY ^ 2) 0 5 q11EdgeS001G017082F02LogH1 q11EdgeS001G017082F02LogH0 q11EdgeS001G017082F02LogH1_exact hBridge32
theorem q11EdgeS001G017082F02LogP0_exact : (q11EdgeS001G017082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G017082F02LogP0 := by
  have hBridge1 : q11EdgeS001G017082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G017082F02LogP1_exact : (q11EdgeS001G017082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G017082F02LogP1 := by
  have hBridge1 : q11EdgeS001G017082F02LogP1 = N3.frac (74913300241040416443201) (3706858311312377205230401) := rfl
  have hBridge2 : q11EdgeS001G017082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082F02LogY = N3.frac (-273702941601) (1925320313951) := rfl
  have hInt4 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273702941601 : Int) * (-273702941601 : Int) * (3706858311312377205230401 : Int) = (74913300241040416443201 : Int) * 1925320313951 * 1925320313951 := rfl
  have hBridge8 : (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) = N3.frac (74913300241040416443201) (3706858311312377205230401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F02LogY ^ 2) = (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) := pow_two q11EdgeS001G017082F02LogY
  have hBridge10 : (q11EdgeS001G017082F02LogY ^ 2) = N3.frac (74913300241040416443201) (3706858311312377205230401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74913300241040416443201 : Int) * (3706858311312377205230401 : Int) = (74913300241040416443201 : Int) * 1 * 3706858311312377205230401 := rfl
  have hBridge15 : (q11EdgeS001G017082F02LogP0 * (q11EdgeS001G017082F02LogY ^ 2)) = N3.frac (74913300241040416443201) (3706858311312377205230401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74913300241040416443201 : Int) * 3706858311312377205230401 = (74913300241040416443201 : Int) * 3706858311312377205230401 := rfl
  have hBridge19 : (q11EdgeS001G017082F02LogP0 * (q11EdgeS001G017082F02LogY ^ 2)) = q11EdgeS001G017082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F02LogY ^ 2) 0 q11EdgeS001G017082F02LogP0 q11EdgeS001G017082F02LogP1 q11EdgeS001G017082F02LogP0_exact hBridge19
theorem q11EdgeS001G017082F02LogP2_exact : (q11EdgeS001G017082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G017082F02LogP2 := by
  have hBridge1 : q11EdgeS001G017082F02LogP2 = N3.frac (5612002553004266116369381305711763019659126401) (13740798540145648799848108751772978065871494620801) := rfl
  have hBridge2 : q11EdgeS001G017082F02LogP1 = N3.frac (74913300241040416443201) (3706858311312377205230401) := rfl
  have hBridge3 : q11EdgeS001G017082F02LogY = N3.frac (-273702941601) (1925320313951) := rfl
  have hInt4 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273702941601 : Int) * (-273702941601 : Int) * (3706858311312377205230401 : Int) = (74913300241040416443201 : Int) * 1925320313951 * 1925320313951 := rfl
  have hBridge8 : (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) = N3.frac (74913300241040416443201) (3706858311312377205230401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F02LogY ^ 2) = (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) := pow_two q11EdgeS001G017082F02LogY
  have hBridge10 : (q11EdgeS001G017082F02LogY ^ 2) = N3.frac (74913300241040416443201) (3706858311312377205230401) := hBridge9.trans hBridge8
  have hInt11 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13740798540145648799848108751772978065871494620801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74913300241040416443201 : Int) * (74913300241040416443201 : Int) * (13740798540145648799848108751772978065871494620801 : Int) = (5612002553004266116369381305711763019659126401 : Int) * 3706858311312377205230401 * 3706858311312377205230401 := rfl
  have hBridge15 : (q11EdgeS001G017082F02LogP1 * (q11EdgeS001G017082F02LogY ^ 2)) = N3.frac (5612002553004266116369381305711763019659126401) (13740798540145648799848108751772978065871494620801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13740798540145648799848108751772978065871494620801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13740798540145648799848108751772978065871494620801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5612002553004266116369381305711763019659126401 : Int) * 13740798540145648799848108751772978065871494620801 = (5612002553004266116369381305711763019659126401 : Int) * 13740798540145648799848108751772978065871494620801 := rfl
  have hBridge19 : (q11EdgeS001G017082F02LogP1 * (q11EdgeS001G017082F02LogY ^ 2)) = q11EdgeS001G017082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F02LogY ^ 2) 1 q11EdgeS001G017082F02LogP1 q11EdgeS001G017082F02LogP2 q11EdgeS001G017082F02LogP1_exact hBridge19
theorem q11EdgeS001G017082F02LogP3_exact : (q11EdgeS001G017082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G017082F02LogP3 := by
  have hBridge1 : q11EdgeS001G017082F02LogP3 = N3.frac (420413632206693921311869870527600843253042732240844387969567296049601) (50935193272607877649808809253597753994245141080368469625284209473332171201) := rfl
  have hBridge2 : q11EdgeS001G017082F02LogP2 = N3.frac (5612002553004266116369381305711763019659126401) (13740798540145648799848108751772978065871494620801) := rfl
  have hBridge3 : q11EdgeS001G017082F02LogY = N3.frac (-273702941601) (1925320313951) := rfl
  have hInt4 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273702941601 : Int) * (-273702941601 : Int) * (3706858311312377205230401 : Int) = (74913300241040416443201 : Int) * 1925320313951 * 1925320313951 := rfl
  have hBridge8 : (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) = N3.frac (74913300241040416443201) (3706858311312377205230401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F02LogY ^ 2) = (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) := pow_two q11EdgeS001G017082F02LogY
  have hBridge10 : (q11EdgeS001G017082F02LogY ^ 2) = N3.frac (74913300241040416443201) (3706858311312377205230401) := hBridge9.trans hBridge8
  have hInt11 : (13740798540145648799848108751772978065871494620801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50935193272607877649808809253597753994245141080368469625284209473332171201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5612002553004266116369381305711763019659126401 : Int) * (74913300241040416443201 : Int) * (50935193272607877649808809253597753994245141080368469625284209473332171201 : Int) = (420413632206693921311869870527600843253042732240844387969567296049601 : Int) * 13740798540145648799848108751772978065871494620801 * 3706858311312377205230401 := rfl
  have hBridge15 : (q11EdgeS001G017082F02LogP2 * (q11EdgeS001G017082F02LogY ^ 2)) = N3.frac (420413632206693921311869870527600843253042732240844387969567296049601) (50935193272607877649808809253597753994245141080368469625284209473332171201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50935193272607877649808809253597753994245141080368469625284209473332171201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50935193272607877649808809253597753994245141080368469625284209473332171201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (420413632206693921311869870527600843253042732240844387969567296049601 : Int) * 50935193272607877649808809253597753994245141080368469625284209473332171201 = (420413632206693921311869870527600843253042732240844387969567296049601 : Int) * 50935193272607877649808809253597753994245141080368469625284209473332171201 := rfl
  have hBridge19 : (q11EdgeS001G017082F02LogP2 * (q11EdgeS001G017082F02LogY ^ 2)) = q11EdgeS001G017082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F02LogY ^ 2) 2 q11EdgeS001G017082F02LogP2 q11EdgeS001G017082F02LogP3 q11EdgeS001G017082F02LogP2_exact hBridge19
theorem q11EdgeS001G017082F02LogP4_exact : (q11EdgeS001G017082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G017082F02LogP4 := by
  have hBridge1 : q11EdgeS001G017082F02LogP4 = N3.frac (31494572654926400720912744157118652200049251340545482664982121158476944565591176850495212801) (188809544520868793232632503489143913281911649432969439946380085285017946136150834334215078781881601) := rfl
  have hBridge2 : q11EdgeS001G017082F02LogP3 = N3.frac (420413632206693921311869870527600843253042732240844387969567296049601) (50935193272607877649808809253597753994245141080368469625284209473332171201) := rfl
  have hBridge3 : q11EdgeS001G017082F02LogY = N3.frac (-273702941601) (1925320313951) := rfl
  have hInt4 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273702941601 : Int) * (-273702941601 : Int) * (3706858311312377205230401 : Int) = (74913300241040416443201 : Int) * 1925320313951 * 1925320313951 := rfl
  have hBridge8 : (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) = N3.frac (74913300241040416443201) (3706858311312377205230401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F02LogY ^ 2) = (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) := pow_two q11EdgeS001G017082F02LogY
  have hBridge10 : (q11EdgeS001G017082F02LogY ^ 2) = N3.frac (74913300241040416443201) (3706858311312377205230401) := hBridge9.trans hBridge8
  have hInt11 : (50935193272607877649808809253597753994245141080368469625284209473332171201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (188809544520868793232632503489143913281911649432969439946380085285017946136150834334215078781881601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (420413632206693921311869870527600843253042732240844387969567296049601 : Int) * (74913300241040416443201 : Int) * (188809544520868793232632503489143913281911649432969439946380085285017946136150834334215078781881601 : Int) = (31494572654926400720912744157118652200049251340545482664982121158476944565591176850495212801 : Int) * 50935193272607877649808809253597753994245141080368469625284209473332171201 * 3706858311312377205230401 := rfl
  have hBridge15 : (q11EdgeS001G017082F02LogP3 * (q11EdgeS001G017082F02LogY ^ 2)) = N3.frac (31494572654926400720912744157118652200049251340545482664982121158476944565591176850495212801) (188809544520868793232632503489143913281911649432969439946380085285017946136150834334215078781881601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (188809544520868793232632503489143913281911649432969439946380085285017946136150834334215078781881601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (188809544520868793232632503489143913281911649432969439946380085285017946136150834334215078781881601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31494572654926400720912744157118652200049251340545482664982121158476944565591176850495212801 : Int) * 188809544520868793232632503489143913281911649432969439946380085285017946136150834334215078781881601 = (31494572654926400720912744157118652200049251340545482664982121158476944565591176850495212801 : Int) * 188809544520868793232632503489143913281911649432969439946380085285017946136150834334215078781881601 := rfl
  have hBridge19 : (q11EdgeS001G017082F02LogP3 * (q11EdgeS001G017082F02LogY ^ 2)) = q11EdgeS001G017082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F02LogY ^ 2) 3 q11EdgeS001G017082F02LogP3 q11EdgeS001G017082F02LogP4 q11EdgeS001G017082F02LogP3_exact hBridge19
theorem q11EdgeS001G017082F02LogP5_exact : (q11EdgeS001G017082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G017082F02LogP5 := by
  have hBridge1 : q11EdgeS001G017082F02LogP5 = N3.frac (2359362377261762843570062851253020205100647991288016443854274188850508470529927232811379887512664370877894024616001) (699890229362286796973178317636354960285800768578489390745130967945528730261022510219974083339592999445012378527729507752001) := rfl
  have hBridge2 : q11EdgeS001G017082F02LogP4 = N3.frac (31494572654926400720912744157118652200049251340545482664982121158476944565591176850495212801) (188809544520868793232632503489143913281911649432969439946380085285017946136150834334215078781881601) := rfl
  have hBridge3 : q11EdgeS001G017082F02LogY = N3.frac (-273702941601) (1925320313951) := rfl
  have hInt4 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273702941601 : Int) * (-273702941601 : Int) * (3706858311312377205230401 : Int) = (74913300241040416443201 : Int) * 1925320313951 * 1925320313951 := rfl
  have hBridge8 : (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) = N3.frac (74913300241040416443201) (3706858311312377205230401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F02LogY ^ 2) = (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) := pow_two q11EdgeS001G017082F02LogY
  have hBridge10 : (q11EdgeS001G017082F02LogY ^ 2) = N3.frac (74913300241040416443201) (3706858311312377205230401) := hBridge9.trans hBridge8
  have hInt11 : (188809544520868793232632503489143913281911649432969439946380085285017946136150834334215078781881601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (699890229362286796973178317636354960285800768578489390745130967945528730261022510219974083339592999445012378527729507752001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31494572654926400720912744157118652200049251340545482664982121158476944565591176850495212801 : Int) * (74913300241040416443201 : Int) * (699890229362286796973178317636354960285800768578489390745130967945528730261022510219974083339592999445012378527729507752001 : Int) = (2359362377261762843570062851253020205100647991288016443854274188850508470529927232811379887512664370877894024616001 : Int) * 188809544520868793232632503489143913281911649432969439946380085285017946136150834334215078781881601 * 3706858311312377205230401 := rfl
  have hBridge15 : (q11EdgeS001G017082F02LogP4 * (q11EdgeS001G017082F02LogY ^ 2)) = N3.frac (2359362377261762843570062851253020205100647991288016443854274188850508470529927232811379887512664370877894024616001) (699890229362286796973178317636354960285800768578489390745130967945528730261022510219974083339592999445012378527729507752001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (699890229362286796973178317636354960285800768578489390745130967945528730261022510219974083339592999445012378527729507752001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (699890229362286796973178317636354960285800768578489390745130967945528730261022510219974083339592999445012378527729507752001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2359362377261762843570062851253020205100647991288016443854274188850508470529927232811379887512664370877894024616001 : Int) * 699890229362286796973178317636354960285800768578489390745130967945528730261022510219974083339592999445012378527729507752001 = (2359362377261762843570062851253020205100647991288016443854274188850508470529927232811379887512664370877894024616001 : Int) * 699890229362286796973178317636354960285800768578489390745130967945528730261022510219974083339592999445012378527729507752001 := rfl
  have hBridge19 : (q11EdgeS001G017082F02LogP4 * (q11EdgeS001G017082F02LogY ^ 2)) = q11EdgeS001G017082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F02LogY ^ 2) 4 q11EdgeS001G017082F02LogP4 q11EdgeS001G017082F02LogP5 q11EdgeS001G017082F02LogP4_exact hBridge19
theorem q11EdgeS001G017082F02LogP6_exact : (q11EdgeS001G017082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G017082F02LogP6 := by
  have hBridge1 : q11EdgeS001G017082F02LogP6 = N3.frac (176747622145225308384813211067034307376035910397811883873828548419929865996596896090560350221120616944209141184552090448108630900252259201) (2594393913717918797141851181597504403420759540739059318389124333196727182300186268518748266197446232053413898623117154430468289383074311852773782401) := rfl
  have hBridge2 : q11EdgeS001G017082F02LogP5 = N3.frac (2359362377261762843570062851253020205100647991288016443854274188850508470529927232811379887512664370877894024616001) (699890229362286796973178317636354960285800768578489390745130967945528730261022510219974083339592999445012378527729507752001) := rfl
  have hBridge3 : q11EdgeS001G017082F02LogY = N3.frac (-273702941601) (1925320313951) := rfl
  have hInt4 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273702941601 : Int) * (-273702941601 : Int) * (3706858311312377205230401 : Int) = (74913300241040416443201 : Int) * 1925320313951 * 1925320313951 := rfl
  have hBridge8 : (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) = N3.frac (74913300241040416443201) (3706858311312377205230401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F02LogY ^ 2) = (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) := pow_two q11EdgeS001G017082F02LogY
  have hBridge10 : (q11EdgeS001G017082F02LogY ^ 2) = N3.frac (74913300241040416443201) (3706858311312377205230401) := hBridge9.trans hBridge8
  have hInt11 : (699890229362286796973178317636354960285800768578489390745130967945528730261022510219974083339592999445012378527729507752001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2594393913717918797141851181597504403420759540739059318389124333196727182300186268518748266197446232053413898623117154430468289383074311852773782401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2359362377261762843570062851253020205100647991288016443854274188850508470529927232811379887512664370877894024616001 : Int) * (74913300241040416443201 : Int) * (2594393913717918797141851181597504403420759540739059318389124333196727182300186268518748266197446232053413898623117154430468289383074311852773782401 : Int) = (176747622145225308384813211067034307376035910397811883873828548419929865996596896090560350221120616944209141184552090448108630900252259201 : Int) * 699890229362286796973178317636354960285800768578489390745130967945528730261022510219974083339592999445012378527729507752001 * 3706858311312377205230401 := rfl
  have hBridge15 : (q11EdgeS001G017082F02LogP5 * (q11EdgeS001G017082F02LogY ^ 2)) = N3.frac (176747622145225308384813211067034307376035910397811883873828548419929865996596896090560350221120616944209141184552090448108630900252259201) (2594393913717918797141851181597504403420759540739059318389124333196727182300186268518748266197446232053413898623117154430468289383074311852773782401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2594393913717918797141851181597504403420759540739059318389124333196727182300186268518748266197446232053413898623117154430468289383074311852773782401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2594393913717918797141851181597504403420759540739059318389124333196727182300186268518748266197446232053413898623117154430468289383074311852773782401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (176747622145225308384813211067034307376035910397811883873828548419929865996596896090560350221120616944209141184552090448108630900252259201 : Int) * 2594393913717918797141851181597504403420759540739059318389124333196727182300186268518748266197446232053413898623117154430468289383074311852773782401 = (176747622145225308384813211067034307376035910397811883873828548419929865996596896090560350221120616944209141184552090448108630900252259201 : Int) * 2594393913717918797141851181597504403420759540739059318389124333196727182300186268518748266197446232053413898623117154430468289383074311852773782401 := rfl
  have hBridge19 : (q11EdgeS001G017082F02LogP5 * (q11EdgeS001G017082F02LogY ^ 2)) = q11EdgeS001G017082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F02LogY ^ 2) 5 q11EdgeS001G017082F02LogP5 q11EdgeS001G017082F02LogP6 q11EdgeS001G017082F02LogP5_exact hBridge19
def q11EdgeS001G017082F02LogPositive : QI := ⟨((3495872645575 : Rat) / 1099511627776), ((3495872645621 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G017082F02LogPositive_exact : logPos q11EdgeS001G017082F02LogArgument q11EdgeS001G017082F02LogK = q11EdgeS001G017082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G017082F02LogArgument q11EdgeS001G017082F02LogK q11EdgeS001G017082F02LogDown q11EdgeS001G017082F02LogUp q11EdgeS001G017082F02LogY q11EdgeS001G017082F02LogH0 q11EdgeS001G017082F02LogP6 q11EdgeS001G017082F02LogPositive
    q11EdgeS001G017082F02LogDown_exact q11EdgeS001G017082F02LogUp_exact q11EdgeS001G017082F02LogY_exact q11EdgeS001G017082F02LogH0_exact q11EdgeS001G017082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F02LogDown = N3.frac (825808686175) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G017082F02LogUp = N3.frac (25806521443) (34359738368) := rfl
  have hBridge6 : q11EdgeS001G017082F02LogY = N3.frac (-273702941601) (1925320313951) := rfl
  have hBridge7 : q11EdgeS001G017082F02LogH0 = N3.frac (271295262518162791588771887603843470321107627969779278060867486470344563621090997288621017206345312964994590125159703989580812) (269457738304480416834673652289996659710033295902718415436875422659028561150493666434690022085743304786329765733175860484520385) := rfl
  have hBridge8 : q11EdgeS001G017082F02LogP6 = N3.frac (176747622145225308384813211067034307376035910397811883873828548419929865996596896090560350221120616944209141184552090448108630900252259201) (2594393913717918797141851181597504403420759540739059318389124333196727182300186268518748266197446232053413898623117154430468289383074311852773782401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (825808686175 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 825808686174 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G017082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1925320313951 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1925320313950 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-273702941601 : Int) * 1 < (0 : Int) * 1925320313951 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273702941600 rfl
  have hBridge16 : q11EdgeS001G017082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G017082F02LogY) = N3.frac (273702941601) (1925320313951) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-273702941601) (1925320313951))
  have hInt18 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (269457738304480416834673652289996659710033295902718415436875422659028561150493666434690022085743304786329765733175860484520385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (518792457308908634570065221889604178969662617892085101563274233576356688578944267618674464159490423412412705534414429404351362623859391135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-273702941601 : Int) * (271295262518162791588771887603843470321107627969779278060867486470344563621090997288621017206345312964994590125159703989580812 : Int) * (518792457308908634570065221889604178969662617892085101563274233576356688578944267618674464159490423412412705534414429404351362623859391135 : Int) = (-74254311393636674748032765960145305180443297815848131935953554172792375715131298322794287614249547361097982458307517741858683699306160012 : Int) * 1925320313951 * 269457738304480416834673652289996659710033295902718415436875422659028561150493666434690022085743304786329765733175860484520385 := rfl
  have hBridge22 : (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogH0) = N3.frac (-74254311393636674748032765960145305180443297815848131935953554172792375715131298322794287614249547361097982458307517741858683699306160012) (518792457308908634570065221889604178969662617892085101563274233576356688578944267618674464159490423412412705534414429404351362623859391135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (518792457308908634570065221889604178969662617892085101563274233576356688578944267618674464159490423412412705534414429404351362623859391135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (518792457308908634570065221889604178969662617892085101563274233576356688578944267618674464159490423412412705534414429404351362623859391135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-74254311393636674748032765960145305180443297815848131935953554172792375715131298322794287614249547361097982458307517741858683699306160012 : Int) * (518792457308908634570065221889604178969662617892085101563274233576356688578944267618674464159490423412412705534414429404351362623859391135 : Int) = (-148508622787273349496065531920290610360886595631696263871907108345584751430262596645588575228499094722195964916615035483717367398612320024 : Int) * 1 * 518792457308908634570065221889604178969662617892085101563274233576356688578944267618674464159490423412412705534414429404351362623859391135 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogH0)) = N3.frac (-148508622787273349496065531920290610360886595631696263871907108345584751430262596645588575228499094722195964916615035483717367398612320024) (518792457308908634570065221889604178969662617892085101563274233576356688578944267618674464159490423412412705534414429404351362623859391135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2594393913717918797141851181597504403420759540739059318389124333196727182300186268518748266197446232053413898623117154430468289383074311852773782401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4995039304471947024167473198434627491712161717326604261449360928774296310071890236830295599604804100451520846698406806394322957514970554201945699222475078576351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (273702941601 : Int) * (176747622145225308384813211067034307376035910397811883873828548419929865996596896090560350221120616944209141184552090448108630900252259201 : Int) * (4995039304471947024167473198434627491712161717326604261449360928774296310071890236830295599604804100451520846698406806394322957514970554201945699222475078576351 : Int) = (48376344102130216921835745943973777928006640330491174730102288840466664937382315915412504743937483656257965644765824775261146524195808156259617920801 : Int) * 1925320313951 * 2594393913717918797141851181597504403420759540739059318389124333196727182300186268518748266197446232053413898623117154430468289383074311852773782401 := rfl
  have hBridge32 : ((-q11EdgeS001G017082F02LogY) * q11EdgeS001G017082F02LogP6) = N3.frac (48376344102130216921835745943973777928006640330491174730102288840466664937382315915412504743937483656257965644765824775261146524195808156259617920801) (4995039304471947024167473198434627491712161717326604261449360928774296310071890236830295599604804100451520846698406806394322957514970554201945699222475078576351) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1925320313951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-273702941601 : Int) * (-273702941601 : Int) * (3706858311312377205230401 : Int) = (74913300241040416443201 : Int) * 1925320313951 * 1925320313951 := rfl
  have hBridge37 : (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) = N3.frac (74913300241040416443201) (3706858311312377205230401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G017082F02LogY ^ 2) = (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogY) := pow_two q11EdgeS001G017082F02LogY
  have hBridge39 : (q11EdgeS001G017082F02LogY ^ 2) = N3.frac (74913300241040416443201) (3706858311312377205230401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3706858311312377205230401 - (74913300241040416443201 : Int) * 1) * (3706858311312377205230401 : Int) = (3631945011071336788787200 : Int) * 1 * 3706858311312377205230401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G017082F02LogY ^ 2)) = N3.frac (3631945011071336788787200) (3706858311312377205230401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4995039304471947024167473198434627491712161717326604261449360928774296310071890236830295599604804100451520846698406806394322957514970554201945699222475078576351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3706858311312377205230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4894092667803974517228593768196942809317621456615395094283566878013829914747755397406596686414112010844596431293716775935095750192281047943832860440801784627200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3631945011071336788787200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (48376344102130216921835745943973777928006640330491174730102288840466664937382315915412504743937483656257965644765824775261146524195808156259617920801 : Int) * 3706858311312377205230401 * (4894092667803974517228593768196942809317621456615395094283566878013829914747755397406596686414112010844596431293716775935095750192281047943832860440801784627200 : Int) = (48376344102130216921835745943973777928006640330491174730102288840466664937382315915412504743937483656257965644765824775261146524195808156259617920801 : Int) * 4995039304471947024167473198434627491712161717326604261449360928774296310071890236830295599604804100451520846698406806394322957514970554201945699222475078576351 * (3631945011071336788787200 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G017082F02LogY) * q11EdgeS001G017082F02LogP6) / ((1 : Rat) - (q11EdgeS001G017082F02LogY ^ 2))) = N3.frac (48376344102130216921835745943973777928006640330491174730102288840466664937382315915412504743937483656257965644765824775261146524195808156259617920801) (4894092667803974517228593768196942809317621456615395094283566878013829914747755397406596686414112010844596431293716775935095750192281047943832860440801784627200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4894092667803974517228593768196942809317621456615395094283566878013829914747755397406596686414112010844596431293716775935095750192281047943832860440801784627200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2447046333901987258614296884098471404658810728307697547141783439006914957373877698703298343207056005422298215646858387967547875096140523971916430220400892313600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (48376344102130216921835745943973777928006640330491174730102288840466664937382315915412504743937483656257965644765824775261146524195808156259617920801 : Int) * (2447046333901987258614296884098471404658810728307697547141783439006914957373877698703298343207056005422298215646858387967547875096140523971916430220400892313600 : Int) = (48376344102130216921835745943973777928006640330491174730102288840466664937382315915412504743937483656257965644765824775261146524195808156259617920801 : Int) * 1 * 4894092667803974517228593768196942809317621456615395094283566878013829914747755397406596686414112010844596431293716775935095750192281047943832860440801784627200 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G017082F02LogY) * q11EdgeS001G017082F02LogP6) / ((1 : Rat) - (q11EdgeS001G017082F02LogY ^ 2)))) = N3.frac (48376344102130216921835745943973777928006640330491174730102288840466664937382315915412504743937483656257965644765824775261146524195808156259617920801) (2447046333901987258614296884098471404658810728307697547141783439006914957373877698703298343207056005422298215646858387967547875096140523971916430220400892313600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G017082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G017082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G017082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G017082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((25806521443 : Int) * 1099511627776 - (825808686175 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G017082F02LogUp - q11EdgeS001G017082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (825808686175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (825808686175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (825808686175 : Int) = (1 : Int) * 1099511627776 * (825808686175 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G017082F02LogUp - q11EdgeS001G017082F02LogDown) / q11EdgeS001G017082F02LogDown) = N3.frac (1) (825808686175) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (518792457308908634570065221889604178969662617892085101563274233576356688578944267618674464159490423412412705534414429404351362623859391135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2447046333901987258614296884098471404658810728307697547141783439006914957373877698703298343207056005422298215646858387967547875096140523971916430220400892313600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (17129324337313910810300078188689299832611675098153882829992484073048404701617143890923088402449392037956087509528008715772835125672983667803415011542806246195200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-148508622787273349496065531920290610360886595631696263871907108345584751430262596645588575228499094722195964916615035483717367398612320024 : Int) * 2447046333901987258614296884098471404658810728307697547141783439006914957373877698703298343207056005422298215646858387967547875096140523971916430220400892313600 - (48376344102130216921835745943973777928006640330491174730102288840466664937382315915412504743937483656257965644765824775261146524195808156259617920801 : Int) * 518792457308908634570065221889604178969662617892085101563274233576356688578944267618674464159490423412412705534414429404351362623859391135) * (17129324337313910810300078188689299832611675098153882829992484073048404701617143890923088402449392037956087509528008715772835125672983667803415011542806246195200 : Int) = (-4903410469732384265554441051872423370502132549483969919382734002644139633688036092246298183470469819571206782334666749892451067096990237097710933893161518490087 : Int) * 518792457308908634570065221889604178969662617892085101563274233576356688578944267618674464159490423412412705534414429404351362623859391135 * 2447046333901987258614296884098471404658810728307697547141783439006914957373877698703298343207056005422298215646858387967547875096140523971916430220400892313600 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082F02LogY) * q11EdgeS001G017082F02LogP6) / ((1 : Rat) - (q11EdgeS001G017082F02LogY ^ 2))))) = N3.frac (-4903410469732384265554441051872423370502132549483969919382734002644139633688036092246298183470469819571206782334666749892451067096990237097710933893161518490087) (17129324337313910810300078188689299832611675098153882829992484073048404701617143890923088402449392037956087509528008715772835125672983667803415011542806246195200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G017082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (17129324337313910810300078188689299832611675098153882829992484073048404701617143890923088402449392037956087509528008715772835125672983667803415011542806246195200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (65343186711555140725326836352116774874159527199378520317048965732759112173527312816326478586003845359634733236419710982409801962558684035504970594569420800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4903410469732384265554441051872423370502132549483969919382734002644139633688036092246298183470469819571206782334666749892451067096990237097710933893161518490087 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 17129324337313910810300078188689299832611675098153882829992484073048404701617143890923088402449392037956087509528008715772835125672983667803415011542806246195200) * (65343186711555140725326836352116774874159527199378520317048965732759112173527312816326478586003845359634733236419710982409801962558684035504970594569420800000000000000000000 : Int) = (207757201678457527465467685837303731403994579771301723972809080555337770419208353238364331867773957312931875419091923735738024721661933075575573788980523195384416191144018993 : Int) * 17129324337313910810300078188689299832611675098153882829992484073048404701617143890923088402449392037956087509528008715772835125672983667803415011542806246195200 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082F02LogY) * q11EdgeS001G017082F02LogP6) / ((1 : Rat) - (q11EdgeS001G017082F02LogY ^ 2))))) + ((q11EdgeS001G017082F02LogK : Rat) * L2.lo)) = N3.frac (207757201678457527465467685837303731403994579771301723972809080555337770419208353238364331867773957312931875419091923735738024721661933075575573788980523195384416191144018993) (65343186711555140725326836352116774874159527199378520317048965732759112173527312816326478586003845359634733236419710982409801962558684035504970594569420800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (518792457308908634570065221889604178969662617892085101563274233576356688578944267618674464159490423412412705534414429404351362623859391135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2447046333901987258614296884098471404658810728307697547141783439006914957373877698703298343207056005422298215646858387967547875096140523971916430220400892313600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (17129324337313910810300078188689299832611675098153882829992484073048404701617143890923088402449392037956087509528008715772835125672983667803415011542806246195200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-148508622787273349496065531920290610360886595631696263871907108345584751430262596645588575228499094722195964916615035483717367398612320024 : Int) * 2447046333901987258614296884098471404658810728307697547141783439006914957373877698703298343207056005422298215646858387967547875096140523971916430220400892313600 + (48376344102130216921835745943973777928006640330491174730102288840466664937382315915412504743937483656257965644765824775261146524195808156259617920801 : Int) * 518792457308908634570065221889604178969662617892085101563274233576356688578944267618674464159490423412412705534414429404351362623859391135) * (17129324337313910810300078188689299832611675098153882829992484073048404701617143890923088402449392037956087509528008715772835125672983667803415011542806246195200 : Int) = (-4903410469055115448124618014966722927286499658491876954755857556422707589921502783122945760654694753156082011147055230865729520243334185758969619705526867598873 : Int) * 518792457308908634570065221889604178969662617892085101563274233576356688578944267618674464159490423412412705534414429404351362623859391135 * 2447046333901987258614296884098471404658810728307697547141783439006914957373877698703298343207056005422298215646858387967547875096140523971916430220400892313600 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082F02LogY) * q11EdgeS001G017082F02LogP6) / ((1 : Rat) - (q11EdgeS001G017082F02LogY ^ 2))))) = N3.frac (-4903410469055115448124618014966722927286499658491876954755857556422707589921502783122945760654694753156082011147055230865729520243334185758969619705526867598873) (17129324337313910810300078188689299832611675098153882829992484073048404701617143890923088402449392037956087509528008715772835125672983667803415011542806246195200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (17129324337313910810300078188689299832611675098153882829992484073048404701617143890923088402449392037956087509528008715772835125672983667803415011542806246195200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (825808686175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (17129324337313910810300078188689299832611675098153882829992484073048404701617143890923088402449392037956087509528008715772835125672983667803415011542806246195200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4903410469055115448124618014966722927286499658491876954755857556422707589921502783122945760654694753156082011147055230865729520243334185758969619705526867598873 : Int) * 825808686175 + (1 : Int) * 17129324337313910810300078188689299832611675098153882829992484073048404701617143890923088402449392037956087509528008715772835125672983667803415011542806246195200) * (17129324337313910810300078188689299832611675098153882829992484073048404701617143890923088402449392037956087509528008715772835125672983667803415011542806246195200 : Int) = (-4903410469034372963062304228739006783357687828768558199427855229443560174109873009426690483564913192161774887978878308886615041215648345583842227503265481629209 : Int) * 17129324337313910810300078188689299832611675098153882829992484073048404701617143890923088402449392037956087509528008715772835125672983667803415011542806246195200 * 825808686175 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082F02LogY) * q11EdgeS001G017082F02LogP6) / ((1 : Rat) - (q11EdgeS001G017082F02LogY ^ 2))))) + ((q11EdgeS001G017082F02LogUp - q11EdgeS001G017082F02LogDown) / q11EdgeS001G017082F02LogDown)) = N3.frac (-4903410469034372963062304228739006783357687828768558199427855229443560174109873009426690483564913192161774887978878308886615041215648345583842227503265481629209) (17129324337313910810300078188689299832611675098153882829992484073048404701617143890923088402449392037956087509528008715772835125672983667803415011542806246195200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G017082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (17129324337313910810300078188689299832611675098153882829992484073048404701617143890923088402449392037956087509528008715772835125672983667803415011542806246195200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (65343186711555140725326836352116774874159527199378520317048965732759112173527312816326478586003845359634733236419710982409801962558684035504970594569420800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4903410469034372963062304228739006783357687828768558199427855229443560174109873009426690483564913192161774887978878308886615041215648345583842227503265481629209 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 17129324337313910810300078188689299832611675098153882829992484073048404701617143890923088402449392037956087509528008715772835125672983667803415011542806246195200) * (65343186711555140725326836352116774874159527199378520317048965732759112173527312816326478586003845359634733236419710982409801962558684035504970594569420800000000000000000000 : Int) = (207757201681120229272786500858131925607165146756084355729087832495841268014911956995020405336606516314335864586755632999332142700440703274751343144824108992503156559253584847 : Int) * 17129324337313910810300078188689299832611675098153882829992484073048404701617143890923088402449392037956087509528008715772835125672983667803415011542806246195200 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082F02LogY) * q11EdgeS001G017082F02LogP6) / ((1 : Rat) - (q11EdgeS001G017082F02LogY ^ 2))))) + ((q11EdgeS001G017082F02LogUp - q11EdgeS001G017082F02LogDown) / q11EdgeS001G017082F02LogDown)) + ((q11EdgeS001G017082F02LogK : Rat) * L2.hi)) = N3.frac (207757201681120229272786500858131925607165146756084355729087832495841268014911956995020405336606516314335864586755632999332142700440703274751343144824108992503156559253584847) (65343186711555140725326836352116774874159527199378520317048965732759112173527312816326478586003845359634733236419710982409801962558684035504970594569420800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (65343186711555140725326836352116774874159527199378520317048965732759112173527312816326478586003845359634733236419710982409801962558684035504970594569420800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3495872645575 : Int) * 65343186711555140725326836352116774874159527199378520317048965732759112173527312816326478586003845359634733236419710982409801962558684035504970594569420800000000000000000000 ≤ (207757201678457527465467685837303731403994579771301723972809080555337770419208353238364331867773957312931875419091923735738024721661933075575573788980523195384416191144018993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42101146496851079282055188260016217942482019187498111675226080861242831678516716297966158253403162180246281302729750751587508509594381327193170025811376388210278640090349568 rfl
  have hInt115 : (207757201678457527465467685837303731403994579771301723972809080555337770419208353238364331867773957312931875419091923735738024721661933075575573788980523195384416191144018993 : Int) * 1099511627776 < ((3495872645575 : Int)+1) * 65343186711555140725326836352116774874159527199378520317048965732759112173527312816326478586003845359634733236419710982409801962558684035504970594569420800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23242040214704061443271648092100556931677508011880408641822884871516280495010596518360320332600683179388451933689960230822293452964302708311800568758044411789721359909650431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082F02LogY) * q11EdgeS001G017082F02LogP6) / ((1 : Rat) - (q11EdgeS001G017082F02LogY ^ 2))))) + ((q11EdgeS001G017082F02LogK : Rat) * L2.lo))) = N3.frac (3495872645575) 1099511627776 := root129_rdn_cert (3495872645575 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (65343186711555140725326836352116774874159527199378520317048965732759112173527312816326478586003845359634733236419710982409801962558684035504970594569420800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3495872645621 : Int)-1) * 65343186711555140725326836352116774874159527199378520317048965732759112173527312816326478586003845359634733236419710982409801962558684035504970594569420800000000000000000000 < (207757201681120229272786500858131925607165146756084355729087832495841268014911956995020405336606516314335864586755632999332142700440703274751343144824108992503156559253584847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29329342924077160384594704377478714216498959094704951912741969360454494380015573876008371904491320114479641040221671569179066481643497710189490708928153283080470688297910271 rfl
  have hInt119 : (207757201681120229272786500858131925607165146756084355729087832495841268014911956995020405336606516314335864586755632999332142700440703274751343144824108992503156559253584847 : Int) * 1099511627776 ≤ (3495872645621 : Int) * 65343186711555140725326836352116774874159527199378520317048965732759112173527312816326478586003845359634733236419710982409801962558684035504970594569420800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36013843787477980340732131974638060657660568104673568404306996372304617793511738940318106681512525245155092196198039413230735480915186325315479885641267516919529311702089728 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082F02LogY) * q11EdgeS001G017082F02LogP6) / ((1 : Rat) - (q11EdgeS001G017082F02LogY ^ 2))))) + ((q11EdgeS001G017082F02LogUp - q11EdgeS001G017082F02LogDown) / q11EdgeS001G017082F02LogDown)) + ((q11EdgeS001G017082F02LogK : Rat) * L2.hi))) = N3.frac (3495872645621) 1099511627776 := root129_rup_cert (3495872645621 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G017082F02LogPositive.lo = N3.frac (3495872645575) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G017082F02LogPositive.hi = N3.frac (3495872645621) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3495872645575 : Int) * 1099511627776 = (3495872645575 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082F02LogY) * q11EdgeS001G017082F02LogP6) / ((1 : Rat) - (q11EdgeS001G017082F02LogY ^ 2))))) + ((q11EdgeS001G017082F02LogK : Rat) * L2.lo))) = q11EdgeS001G017082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3495872645621 : Int) * 1099511627776 = (3495872645621 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G017082F02LogY * q11EdgeS001G017082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082F02LogY) * q11EdgeS001G017082F02LogP6) / ((1 : Rat) - (q11EdgeS001G017082F02LogY ^ 2))))) + ((q11EdgeS001G017082F02LogUp - q11EdgeS001G017082F02LogDown) / q11EdgeS001G017082F02LogDown)) + ((q11EdgeS001G017082F02LogK : Rat) * L2.hi))) = q11EdgeS001G017082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G017082F02LogValue : QI := ⟨((3495872645575 : Rat) / 1099511627776), ((3495872645621 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G017082F02LogValue_exact : logI q11EdgeS001G017082F02LogArgument = q11EdgeS001G017082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G017082F02LogArgument q11EdgeS001G017082F02LogK q11EdgeS001G017082F02LogPositive q11EdgeS001G017082F02LogValue q11EdgeS001G017082F02LogK_exact q11EdgeS001G017082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F02LogArgument = N3.frac (37699844772763983317160627803420434462818521) (1568591884041326121709456102087488025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1568591884041326121709456102087488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1568591884041326121709456102087488024999999 rfl
  have hInt7 : (0 : Int) * 1568591884041326121709456102087488025000000 < (37699844772763983317160627803420434462818521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37699844772763983317160627803420434462818520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G017082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082F02LogPositive.lo = N3.frac (3495872645575) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G017082F02LogPositive.hi = N3.frac (3495872645621) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G017082F02LogValue.lo = N3.frac (3495872645575) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G017082F02LogValue.hi = N3.frac (3495872645621) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3495872645575 : Int) * 1099511627776 = (3495872645575 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G017082F02LogPositive.lo = q11EdgeS001G017082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3495872645621 : Int) * 1099511627776 = (3495872645621 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G017082F02LogPositive.hi = q11EdgeS001G017082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G017082F02AtanMagnitude : Rat := ((6138720313474279682789 : Rat) / 126323733725000000000)
def q11EdgeS001G017082F02AtanReduced : Rat := ((126323733725000000000 : Rat) / 6138720313474279682789)
def q11EdgeS001G017082F02AtanRatio : Rat := ((126323733725000000000 : Rat) / 6138720313474279682789)
def q11EdgeS001G017082F02AtanDown : Rat := ((22625955737 : Rat) / 1099511627776)
def q11EdgeS001G017082F02AtanUp : Rat := ((11312977869 : Rat) / 549755813888)
def q11EdgeS001G017082F02AtanIndex : Nat := 0
theorem q11EdgeS001G017082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G017082F02AtanArgument = q11EdgeS001G017082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G017082F02AtanArgument = N3.frac (6138720313474279682789) (126323733725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt5 : (0 : Int) * 126323733725000000000 ≤ (6138720313474279682789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6138720313474279682789 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G017082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G017082F02AtanMagnitude = N3.frac (6138720313474279682789) (126323733725000000000) := rfl
  have hInt8 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6138720313474279682789 : Int) * 126323733725000000000 = (6138720313474279682789 : Int) * 126323733725000000000 := rfl
  have hBridge11 : q11EdgeS001G017082F02AtanArgument = q11EdgeS001G017082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G017082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G017082F02AtanMagnitude = q11EdgeS001G017082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G017082F02AtanMagnitude = N3.frac (6138720313474279682789) (126323733725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt5 : (1 : Int) * 126323733725000000000 < (6138720313474279682789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6012396579749279682788 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G017082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6138720313474279682789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6138720313474279682789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 126323733725000000000 * (6138720313474279682789 : Int) = (126323733725000000000 : Int) * 1 * (6138720313474279682789 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G017082F02AtanMagnitude) = N3.frac (126323733725000000000) (6138720313474279682789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G017082F02AtanReduced = N3.frac (126323733725000000000) (6138720313474279682789) := rfl
  have hInt14 : (6138720313474279682789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6138720313474279682789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (126323733725000000000 : Int) * 6138720313474279682789 = (126323733725000000000 : Int) * 6138720313474279682789 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G017082F02AtanMagnitude) = q11EdgeS001G017082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G017082F02AtanIndex_exact : atIdx q11EdgeS001G017082F02AtanReduced = q11EdgeS001G017082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G017082F02AtanReduced = N3.frac (126323733725000000000) (6138720313474279682789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6138720313474279682789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6138720313474279682788 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (126323733725000000000 : Int) * 8 < (1 : Int) * 6138720313474279682789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5128130443674279682788 rfl
  have hBridge13 : q11EdgeS001G017082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G017082F02AtanIndex]
theorem q11EdgeS001G017082F02AtanRatio_exact : (q11EdgeS001G017082F02AtanReduced - (q11EdgeS001G017082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G017082F02AtanReduced * ((q11EdgeS001G017082F02AtanIndex : Rat) / 4)) = q11EdgeS001G017082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G017082F02AtanReduced = N3.frac (126323733725000000000) (6138720313474279682789) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G017082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G017082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G017082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G017082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6138720313474279682789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6138720313474279682789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((126323733725000000000 : Int) * 1 - (0 : Int) * 6138720313474279682789) * (6138720313474279682789 : Int) = (126323733725000000000 : Int) * 6138720313474279682789 * 1 := rfl
  have hBridge16 : (q11EdgeS001G017082F02AtanReduced - ((q11EdgeS001G017082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (126323733725000000000) (6138720313474279682789) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6138720313474279682789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126323733725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6138720313474279682789 * 1 := rfl
  have hBridge22 : (q11EdgeS001G017082F02AtanReduced * ((q11EdgeS001G017082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G017082F02AtanReduced * ((q11EdgeS001G017082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6138720313474279682789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6138720313474279682789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (126323733725000000000 : Int) * 1 * (6138720313474279682789 : Int) = (126323733725000000000 : Int) * 6138720313474279682789 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082F02AtanReduced - ((q11EdgeS001G017082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082F02AtanReduced * ((q11EdgeS001G017082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (126323733725000000000) (6138720313474279682789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G017082F02AtanRatio = N3.frac (126323733725000000000) (6138720313474279682789) := rfl
  have hInt35 : (6138720313474279682789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6138720313474279682789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (126323733725000000000 : Int) * 6138720313474279682789 = (126323733725000000000 : Int) * 6138720313474279682789 := rfl
  have hBridge38 : ((q11EdgeS001G017082F02AtanReduced - ((q11EdgeS001G017082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082F02AtanReduced * ((q11EdgeS001G017082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G017082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G017082F02AtanDown_exact : rdn q11EdgeS001G017082F02AtanRatio = q11EdgeS001G017082F02AtanDown := by
  have hBridge1 : q11EdgeS001G017082F02AtanRatio = N3.frac (126323733725000000000) (6138720313474279682789) := rfl
  have hInt2 : 0 < (6138720313474279682789 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (22625955737 : Int) * 6138720313474279682789 ≤ (126323733725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224921154857685289507 rfl
  have hInt4 : (126323733725000000000 : Int) * 1099511627776 < ((22625955737 : Int)+1) * 6138720313474279682789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5913799158616594393281 rfl
  have hBridge5 : (rdn q11EdgeS001G017082F02AtanRatio) = N3.frac (22625955737) 1099511627776 := root129_rdn_cert (22625955737 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082F02AtanDown = N3.frac (22625955737) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22625955737 : Int) * 1099511627776 = (22625955737 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G017082F02AtanRatio) = q11EdgeS001G017082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G017082F02AtanUp_exact : rup q11EdgeS001G017082F02AtanRatio = q11EdgeS001G017082F02AtanUp := by
  have hBridge1 : q11EdgeS001G017082F02AtanRatio = N3.frac (126323733725000000000) (6138720313474279682789) := rfl
  have hInt2 : 0 < (6138720313474279682789 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((22625955738 : Int)-1) * 6138720313474279682789 < (126323733725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224921154857685289506 rfl
  have hInt4 : (126323733725000000000 : Int) * 1099511627776 ≤ (22625955738 : Int) * 6138720313474279682789 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5913799158616594393282 rfl
  have hBridge5 : (rup q11EdgeS001G017082F02AtanRatio) = N3.frac (22625955738) 1099511627776 := root129_rup_cert (22625955738 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082F02AtanUp = N3.frac (11312977869) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22625955738 : Int) * 549755813888 = (11312977869 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G017082F02AtanRatio) = q11EdgeS001G017082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G017082F02AtanH0 : Rat := ((116184846418349226084449351692876298502671689291958043321992779671081511066449160682110658430310975947330525801250320258569 : Rat) / (45 * 2 ^ 400))
def q11EdgeS001G017082F02AtanH1 : Rat := ((32031667420558017267510637166413916619099638138706486608139322103536308713845883238191913384687079 : Rat) / (45 * 2 ^ 320))
def q11EdgeS001G017082F02AtanH2 : Rat := ((15896815359651627734298666213152020641220417102794943298999423985040144169 : Rat) / (45 * 2 ^ 240))
def q11EdgeS001G017082F02AtanH3 : Rat := ((13149184006421373933316507066744318494117586193789 : Rat) / (63 * 2 ^ 160))
def q11EdgeS001G017082F02AtanH4 : Rat := ((1208506964627618797531765 : Rat) / (9 * 2 ^ 80))
def q11EdgeS001G017082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082F02AtanP1 : Rat := ((511933873012683213169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G017082F02AtanP2 : Rat := ((262076290337766061879542410970290295022561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G017082F02AtanP3 : Rat := ((134165730337409027682846427889850279863724671046336040827305809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G017082F02AtanP4 : Rat := ((68683981957205052884687716487112834530387641005407700113413869238988463691498998721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G017082F02AtanP5 : Rat := ((35161656897285236562886986617954040653351369172936708322157132673723380399788142081794674886928501356849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G017082F02AtanP6 : Rat := ((18000443196970357129163450913352071893001178310805643324711604141629150698330480513957220154103006069377428800547621605144481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G017082F02AtanH6_exact : hsum (-q11EdgeS001G017082F02AtanDown ^ 2) 6 0 = q11EdgeS001G017082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G017082F02AtanDown = N3.frac (22625955737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22625955737 : Int) * (22625955737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (511933873012683213169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanDown) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F02AtanDown ^ 2) = (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanDown) := pow_two q11EdgeS001G017082F02AtanDown
  have hBridge8 : (q11EdgeS001G017082F02AtanDown ^ 2) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F02AtanDown ^ 2)) = N3.frac (-511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G017082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G017082F02AtanH5_exact : hsum (-q11EdgeS001G017082F02AtanDown ^ 2) 5 1 = q11EdgeS001G017082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G017082F02AtanDown = N3.frac (22625955737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22625955737 : Int) * (22625955737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (511933873012683213169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanDown) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F02AtanDown ^ 2) = (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanDown) := pow_two q11EdgeS001G017082F02AtanDown
  have hBridge8 : (q11EdgeS001G017082F02AtanDown ^ 2) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F02AtanDown ^ 2)) = N3.frac (-511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-511933873012683213169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F02AtanDown ^ 2)) * q11EdgeS001G017082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082F02AtanDown ^ 2)) * q11EdgeS001G017082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082F02AtanDown ^ 2)) * q11EdgeS001G017082F02AtanH6)) = q11EdgeS001G017082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F02AtanDown ^ 2) 5 0 q11EdgeS001G017082F02AtanH6 q11EdgeS001G017082F02AtanH5 q11EdgeS001G017082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cf2ddfb5d728fea9 : q11EdgeS001G017082F02AtanH4 = N3.frac (1208506964627618797531765) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G017082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F02AtanH4_exact : hsum (-q11EdgeS001G017082F02AtanDown ^ 2) 4 2 = q11EdgeS001G017082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G017082F02AtanDown = N3.frac (22625955737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22625955737 : Int) * (22625955737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (511933873012683213169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanDown) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F02AtanDown ^ 2) = (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanDown) := pow_two q11EdgeS001G017082F02AtanDown
  have hBridge8 : (q11EdgeS001G017082F02AtanDown ^ 2) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F02AtanDown ^ 2)) = N3.frac (-511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F02AtanH4 = N3.frac (1208506964627618797531765) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cf2ddfb5d728fea9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-511933873012683213169 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-46539443001153019379 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F02AtanDown ^ 2)) * q11EdgeS001G017082F02AtanH5) = N3.frac (-46539443001153019379) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-46539443001153019379 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208506964627618797531765 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082F02AtanDown ^ 2)) * q11EdgeS001G017082F02AtanH5)) = N3.frac (1208506964627618797531765) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208506964627618797531765 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208506964627618797531765 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082F02AtanDown ^ 2)) * q11EdgeS001G017082F02AtanH5)) = q11EdgeS001G017082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F02AtanDown ^ 2) 4 1 q11EdgeS001G017082F02AtanH5 q11EdgeS001G017082F02AtanH4 q11EdgeS001G017082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_042b71663607f108 : q11EdgeS001G017082F02AtanH3 = N3.frac (13149184006421373933316507066744318494117586193789) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G017082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F02AtanH3_exact : hsum (-q11EdgeS001G017082F02AtanDown ^ 2) 3 3 = q11EdgeS001G017082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G017082F02AtanDown = N3.frac (22625955737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22625955737 : Int) * (22625955737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (511933873012683213169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanDown) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F02AtanDown ^ 2) = (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanDown) := pow_two q11EdgeS001G017082F02AtanDown
  have hBridge8 : (q11EdgeS001G017082F02AtanDown ^ 2) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F02AtanDown ^ 2)) = N3.frac (-511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F02AtanH3 = N3.frac (13149184006421373933316507066744318494117586193789) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_042b71663607f108
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F02AtanH4 = N3.frac (1208506964627618797531765) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cf2ddfb5d728fea9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-511933873012683213169 : Int) * (1208506964627618797531765 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-618675650964618645236632528889811826543813285 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F02AtanDown ^ 2)) * q11EdgeS001G017082F02AtanH4) = N3.frac (-618675650964618645236632528889811826543813285) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-618675650964618645236632528889811826543813285 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13149184006421373933316507066744318494117586193789 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082F02AtanDown ^ 2)) * q11EdgeS001G017082F02AtanH4)) = N3.frac (13149184006421373933316507066744318494117586193789) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13149184006421373933316507066744318494117586193789 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13149184006421373933316507066744318494117586193789 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082F02AtanDown ^ 2)) * q11EdgeS001G017082F02AtanH4)) = q11EdgeS001G017082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F02AtanDown ^ 2) 3 2 q11EdgeS001G017082F02AtanH4 q11EdgeS001G017082F02AtanH3 q11EdgeS001G017082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5117f12c428e032e : q11EdgeS001G017082F02AtanH2 = N3.frac (15896815359651627734298666213152020641220417102794943298999423985040144169) (((45 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G017082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F02AtanH2_exact : hsum (-q11EdgeS001G017082F02AtanDown ^ 2) 2 4 = q11EdgeS001G017082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G017082F02AtanDown = N3.frac (22625955737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22625955737 : Int) * (22625955737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (511933873012683213169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanDown) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F02AtanDown ^ 2) = (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanDown) := pow_two q11EdgeS001G017082F02AtanDown
  have hBridge8 : (q11EdgeS001G017082F02AtanDown ^ 2) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F02AtanDown ^ 2)) = N3.frac (-511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F02AtanH2 = N3.frac (15896815359651627734298666213152020641220417102794943298999423985040144169) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5117f12c428e032e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F02AtanH3 = N3.frac (13149184006421373933316507066744318494117586193789) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_042b71663607f108
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-511933873012683213169 : Int) * (13149184006421373933316507066744318494117586193789 : Int) * (((9 * 2 ^ 240 : Nat) : Int) : Int) = (-961644670766246390202258706849200245387593817125464819006365318686763 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F02AtanDown ^ 2)) * q11EdgeS001G017082F02AtanH3) = N3.frac (-961644670766246390202258706849200245387593817125464819006365318686763) (((9 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 240 : Nat) : Int) + (-961644670766246390202258706849200245387593817125464819006365318686763 : Int) * 5) * (((45 * 2 ^ 240 : Nat) : Int) : Int) = (15896815359651627734298666213152020641220417102794943298999423985040144169 : Int) * 5 * ((9 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082F02AtanDown ^ 2)) * q11EdgeS001G017082F02AtanH3)) = N3.frac (15896815359651627734298666213152020641220417102794943298999423985040144169) (((45 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (15896815359651627734298666213152020641220417102794943298999423985040144169 : Int) * ((45 * 2 ^ 240 : Nat) : Int) = (15896815359651627734298666213152020641220417102794943298999423985040144169 : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082F02AtanDown ^ 2)) * q11EdgeS001G017082F02AtanH3)) = q11EdgeS001G017082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F02AtanDown ^ 2) 2 3 q11EdgeS001G017082F02AtanH3 q11EdgeS001G017082F02AtanH2 q11EdgeS001G017082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1e6bb843fcf7bdc8 : q11EdgeS001G017082F02AtanH1 = N3.frac (32031667420558017267510637166413916619099638138706486608139322103536308713845883238191913384687079) (((45 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G017082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F02AtanH1_exact : hsum (-q11EdgeS001G017082F02AtanDown ^ 2) 1 5 = q11EdgeS001G017082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G017082F02AtanDown = N3.frac (22625955737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22625955737 : Int) * (22625955737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (511933873012683213169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanDown) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F02AtanDown ^ 2) = (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanDown) := pow_two q11EdgeS001G017082F02AtanDown
  have hBridge8 : (q11EdgeS001G017082F02AtanDown ^ 2) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F02AtanDown ^ 2)) = N3.frac (-511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F02AtanH1 = N3.frac (32031667420558017267510637166413916619099638138706486608139322103536308713845883238191913384687079) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1e6bb843fcf7bdc8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F02AtanH2 = N3.frac (15896815359651627734298666213152020641220417102794943298999423985040144169) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5117f12c428e032e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-511933873012683213169 : Int) * (15896815359651627734298666213152020641220417102794943298999423985040144169 : Int) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (-8138118255633968414688426129365099940929696643304941066302013796987172863725012152517919361561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F02AtanDown ^ 2)) * q11EdgeS001G017082F02AtanH2) = N3.frac (-8138118255633968414688426129365099940929696643304941066302013796987172863725012152517919361561) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 320 : Nat) : Int) + (-8138118255633968414688426129365099940929696643304941066302013796987172863725012152517919361561 : Int) * 3) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (32031667420558017267510637166413916619099638138706486608139322103536308713845883238191913384687079 : Int) * 3 * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082F02AtanDown ^ 2)) * q11EdgeS001G017082F02AtanH2)) = N3.frac (32031667420558017267510637166413916619099638138706486608139322103536308713845883238191913384687079) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (32031667420558017267510637166413916619099638138706486608139322103536308713845883238191913384687079 : Int) * ((45 * 2 ^ 320 : Nat) : Int) = (32031667420558017267510637166413916619099638138706486608139322103536308713845883238191913384687079 : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082F02AtanDown ^ 2)) * q11EdgeS001G017082F02AtanH2)) = q11EdgeS001G017082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F02AtanDown ^ 2) 1 4 q11EdgeS001G017082F02AtanH2 q11EdgeS001G017082F02AtanH1 q11EdgeS001G017082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1531cbaec9d4be9e : q11EdgeS001G017082F02AtanH0 = N3.frac (116184846418349226084449351692876298502671689291958043321992779671081511066449160682110658430310975947330525801250320258569) (((45 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G017082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F02AtanH0_exact : hsum (-q11EdgeS001G017082F02AtanDown ^ 2) 0 6 = q11EdgeS001G017082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G017082F02AtanDown = N3.frac (22625955737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22625955737 : Int) * (22625955737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (511933873012683213169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanDown) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082F02AtanDown ^ 2) = (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanDown) := pow_two q11EdgeS001G017082F02AtanDown
  have hBridge8 : (q11EdgeS001G017082F02AtanDown ^ 2) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082F02AtanDown ^ 2)) = N3.frac (-511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082F02AtanH0 = N3.frac (116184846418349226084449351692876298502671689291958043321992779671081511066449160682110658430310975947330525801250320258569) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1531cbaec9d4be9e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082F02AtanH1 = N3.frac (32031667420558017267510637166413916619099638138706486608139322103536308713845883238191913384687079) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1e6bb843fcf7bdc8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-511933873012683213169 : Int) * (32031667420558017267510637166413916619099638138706486608139322103536308713845883238191913384687079 : Int) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (-16398095561660450067011047259235842165071385357014755386891373247631924308693076223382467295226467285116937523316943351 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082F02AtanDown ^ 2)) * q11EdgeS001G017082F02AtanH1) = N3.frac (-16398095561660450067011047259235842165071385357014755386891373247631924308693076223382467295226467285116937523316943351) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 400 : Nat) : Int) + (-16398095561660450067011047259235842165071385357014755386891373247631924308693076223382467295226467285116937523316943351 : Int) * 1) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (116184846418349226084449351692876298502671689291958043321992779671081511066449160682110658430310975947330525801250320258569 : Int) * 1 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082F02AtanDown ^ 2)) * q11EdgeS001G017082F02AtanH1)) = N3.frac (116184846418349226084449351692876298502671689291958043321992779671081511066449160682110658430310975947330525801250320258569) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (116184846418349226084449351692876298502671689291958043321992779671081511066449160682110658430310975947330525801250320258569 : Int) * ((45 * 2 ^ 400 : Nat) : Int) = (116184846418349226084449351692876298502671689291958043321992779671081511066449160682110658430310975947330525801250320258569 : Int) * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082F02AtanDown ^ 2)) * q11EdgeS001G017082F02AtanH1)) = q11EdgeS001G017082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082F02AtanDown ^ 2) 0 5 q11EdgeS001G017082F02AtanH1 q11EdgeS001G017082F02AtanH0 q11EdgeS001G017082F02AtanH1_exact hBridge33
theorem q11EdgeS001G017082F02AtanP0_exact : (q11EdgeS001G017082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G017082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G017082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_28df281da92cc86d : q11EdgeS001G017082F02AtanP1 = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G017082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F02AtanP1_exact : (q11EdgeS001G017082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G017082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G017082F02AtanP1 = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_28df281da92cc86d
  have hBridge2 : q11EdgeS001G017082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082F02AtanDown = N3.frac (22625955737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22625955737 : Int) * (22625955737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (511933873012683213169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanDown) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F02AtanDown ^ 2) = (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanDown) := pow_two q11EdgeS001G017082F02AtanDown
  have hBridge10 : (q11EdgeS001G017082F02AtanDown ^ 2) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (511933873012683213169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (511933873012683213169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F02AtanP0 * (q11EdgeS001G017082F02AtanDown ^ 2)) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (511933873012683213169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (511933873012683213169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F02AtanP0 * (q11EdgeS001G017082F02AtanDown ^ 2)) = q11EdgeS001G017082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F02AtanDown ^ 2) 0 q11EdgeS001G017082F02AtanP0 q11EdgeS001G017082F02AtanP1 q11EdgeS001G017082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c8275e724116b407 : q11EdgeS001G017082F02AtanP2 = N3.frac (262076290337766061879542410970290295022561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G017082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F02AtanP2_exact : (q11EdgeS001G017082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G017082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G017082F02AtanP2 = N3.frac (262076290337766061879542410970290295022561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c8275e724116b407
  have hBridge2 : q11EdgeS001G017082F02AtanP1 = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_28df281da92cc86d
  have hBridge3 : q11EdgeS001G017082F02AtanDown = N3.frac (22625955737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22625955737 : Int) * (22625955737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (511933873012683213169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanDown) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F02AtanDown ^ 2) = (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanDown) := pow_two q11EdgeS001G017082F02AtanDown
  have hBridge10 : (q11EdgeS001G017082F02AtanDown ^ 2) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (511933873012683213169 : Int) * (511933873012683213169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (262076290337766061879542410970290295022561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F02AtanP1 * (q11EdgeS001G017082F02AtanDown ^ 2)) = N3.frac (262076290337766061879542410970290295022561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (262076290337766061879542410970290295022561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (262076290337766061879542410970290295022561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F02AtanP1 * (q11EdgeS001G017082F02AtanDown ^ 2)) = q11EdgeS001G017082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F02AtanDown ^ 2) 1 q11EdgeS001G017082F02AtanP1 q11EdgeS001G017082F02AtanP2 q11EdgeS001G017082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_109e9ff01b8a7a5f : q11EdgeS001G017082F02AtanP3 = N3.frac (134165730337409027682846427889850279863724671046336040827305809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G017082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F02AtanP3_exact : (q11EdgeS001G017082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G017082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G017082F02AtanP3 = N3.frac (134165730337409027682846427889850279863724671046336040827305809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_109e9ff01b8a7a5f
  have hBridge2 : q11EdgeS001G017082F02AtanP2 = N3.frac (262076290337766061879542410970290295022561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c8275e724116b407
  have hBridge3 : q11EdgeS001G017082F02AtanDown = N3.frac (22625955737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22625955737 : Int) * (22625955737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (511933873012683213169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanDown) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F02AtanDown ^ 2) = (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanDown) := pow_two q11EdgeS001G017082F02AtanDown
  have hBridge10 : (q11EdgeS001G017082F02AtanDown ^ 2) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (262076290337766061879542410970290295022561 : Int) * (511933873012683213169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (134165730337409027682846427889850279863724671046336040827305809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F02AtanP2 * (q11EdgeS001G017082F02AtanDown ^ 2)) = N3.frac (134165730337409027682846427889850279863724671046336040827305809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (134165730337409027682846427889850279863724671046336040827305809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (134165730337409027682846427889850279863724671046336040827305809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F02AtanP2 * (q11EdgeS001G017082F02AtanDown ^ 2)) = q11EdgeS001G017082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F02AtanDown ^ 2) 2 q11EdgeS001G017082F02AtanP2 q11EdgeS001G017082F02AtanP3 q11EdgeS001G017082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1eaca445b71adfa4 : q11EdgeS001G017082F02AtanP4 = N3.frac (68683981957205052884687716487112834530387641005407700113413869238988463691498998721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G017082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F02AtanP4_exact : (q11EdgeS001G017082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G017082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G017082F02AtanP4 = N3.frac (68683981957205052884687716487112834530387641005407700113413869238988463691498998721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1eaca445b71adfa4
  have hBridge2 : q11EdgeS001G017082F02AtanP3 = N3.frac (134165730337409027682846427889850279863724671046336040827305809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_109e9ff01b8a7a5f
  have hBridge3 : q11EdgeS001G017082F02AtanDown = N3.frac (22625955737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22625955737 : Int) * (22625955737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (511933873012683213169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanDown) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F02AtanDown ^ 2) = (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanDown) := pow_two q11EdgeS001G017082F02AtanDown
  have hBridge10 : (q11EdgeS001G017082F02AtanDown ^ 2) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (134165730337409027682846427889850279863724671046336040827305809 : Int) * (511933873012683213169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (68683981957205052884687716487112834530387641005407700113413869238988463691498998721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F02AtanP3 * (q11EdgeS001G017082F02AtanDown ^ 2)) = N3.frac (68683981957205052884687716487112834530387641005407700113413869238988463691498998721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68683981957205052884687716487112834530387641005407700113413869238988463691498998721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (68683981957205052884687716487112834530387641005407700113413869238988463691498998721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F02AtanP3 * (q11EdgeS001G017082F02AtanDown ^ 2)) = q11EdgeS001G017082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F02AtanDown ^ 2) 3 q11EdgeS001G017082F02AtanP3 q11EdgeS001G017082F02AtanP4 q11EdgeS001G017082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f1907881e9acc0f2 : q11EdgeS001G017082F02AtanP5 = N3.frac (35161656897285236562886986617954040653351369172936708322157132673723380399788142081794674886928501356849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G017082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F02AtanP5_exact : (q11EdgeS001G017082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G017082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G017082F02AtanP5 = N3.frac (35161656897285236562886986617954040653351369172936708322157132673723380399788142081794674886928501356849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f1907881e9acc0f2
  have hBridge2 : q11EdgeS001G017082F02AtanP4 = N3.frac (68683981957205052884687716487112834530387641005407700113413869238988463691498998721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1eaca445b71adfa4
  have hBridge3 : q11EdgeS001G017082F02AtanDown = N3.frac (22625955737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22625955737 : Int) * (22625955737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (511933873012683213169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanDown) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F02AtanDown ^ 2) = (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanDown) := pow_two q11EdgeS001G017082F02AtanDown
  have hBridge10 : (q11EdgeS001G017082F02AtanDown ^ 2) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68683981957205052884687716487112834530387641005407700113413869238988463691498998721 : Int) * (511933873012683213169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (35161656897285236562886986617954040653351369172936708322157132673723380399788142081794674886928501356849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F02AtanP4 * (q11EdgeS001G017082F02AtanDown ^ 2)) = N3.frac (35161656897285236562886986617954040653351369172936708322157132673723380399788142081794674886928501356849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35161656897285236562886986617954040653351369172936708322157132673723380399788142081794674886928501356849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (35161656897285236562886986617954040653351369172936708322157132673723380399788142081794674886928501356849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F02AtanP4 * (q11EdgeS001G017082F02AtanDown ^ 2)) = q11EdgeS001G017082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F02AtanDown ^ 2) 4 q11EdgeS001G017082F02AtanP4 q11EdgeS001G017082F02AtanP5 q11EdgeS001G017082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bb7ead82ea538042 : q11EdgeS001G017082F02AtanP6 = N3.frac (18000443196970357129163450913352071893001178310805643324711604141629150698330480513957220154103006069377428800547621605144481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G017082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F02AtanP6_exact : (q11EdgeS001G017082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G017082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G017082F02AtanP6 = N3.frac (18000443196970357129163450913352071893001178310805643324711604141629150698330480513957220154103006069377428800547621605144481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bb7ead82ea538042
  have hBridge2 : q11EdgeS001G017082F02AtanP5 = N3.frac (35161656897285236562886986617954040653351369172936708322157132673723380399788142081794674886928501356849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f1907881e9acc0f2
  have hBridge3 : q11EdgeS001G017082F02AtanDown = N3.frac (22625955737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22625955737 : Int) * (22625955737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (511933873012683213169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanDown) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082F02AtanDown ^ 2) = (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanDown) := pow_two q11EdgeS001G017082F02AtanDown
  have hBridge10 : (q11EdgeS001G017082F02AtanDown ^ 2) = N3.frac (511933873012683213169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35161656897285236562886986617954040653351369172936708322157132673723380399788142081794674886928501356849 : Int) * (511933873012683213169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (18000443196970357129163450913352071893001178310805643324711604141629150698330480513957220154103006069377428800547621605144481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082F02AtanP5 * (q11EdgeS001G017082F02AtanDown ^ 2)) = N3.frac (18000443196970357129163450913352071893001178310805643324711604141629150698330480513957220154103006069377428800547621605144481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18000443196970357129163450913352071893001178310805643324711604141629150698330480513957220154103006069377428800547621605144481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (18000443196970357129163450913352071893001178310805643324711604141629150698330480513957220154103006069377428800547621605144481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082F02AtanP5 * (q11EdgeS001G017082F02AtanDown ^ 2)) = q11EdgeS001G017082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082F02AtanDown ^ 2) 5 q11EdgeS001G017082F02AtanP5 q11EdgeS001G017082F02AtanP6 q11EdgeS001G017082F02AtanP5_exact hBridge19
def q11EdgeS001G017082F02AtanSeries : QI := ⟨((41314207540909292161232852665204122581524660339625378395377524648790179875198805949272141412907233195776855365381776943428136082460153140639938198616334434299 : Rat) / (585 * 2 ^ 520)), ((41314207542735515063204363071354250027515160745386639166921878553492208658900374501105593334526851794340604505162922602217952801820915560314197998194139561989 : Rat) / (585 * 2 ^ 520))⟩
def q11EdgeS001G017082F02AtanShifted : QI := ⟨((41314207540909292161232852665204122581524660339625378395377524648790179875198805949272141412907233195776855365381776943428136082460153140639938198616334434299 : Rat) / (585 * 2 ^ 520)), ((41314207542735515063204363071354250027515160745386639166921878553492208658900374501105593334526851794340604505162922602217952801820915560314197998194139561989 : Rat) / (585 * 2 ^ 520))⟩
def q11EdgeS001G017082F02AtanPositive : QI := ⟨((59371404360939943791319269839901516226140233336020151858586003628300199133124524491612839442511968044568522527144222265187108109847930788954647906960210599633956372132374991 : Rat) / (11157989501953125 * 2 ^ 520)), ((59371404360974776229063625556303401147293331067122481081299491311237089028467179127249976070230677810475676469524145569658011746299095095109920404271371463877766825859634737 : Rat) / (11157989501953125 * 2 ^ 520))⟩
def q11EdgeS001G017082F02AtanValue : QI := ⟨((426121515843 : Rat) / 274877906944), ((852243031687 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b74733a51026dc3c : q11EdgeS001G017082F02AtanSeries.lo = N3.frac (41314207540909292161232852665204122581524660339625378395377524648790179875198805949272141412907233195776855365381776943428136082460153140639938198616334434299) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_08990441ee14c7fc : q11EdgeS001G017082F02AtanSeries.hi = N3.frac (41314207542735515063204363071354250027515160745386639166921878553492208658900374501105593334526851794340604505162922602217952801820915560314197998194139561989) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F02AtanSeries_exact : atser q11EdgeS001G017082F02AtanRatio = q11EdgeS001G017082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G017082F02AtanRatio q11EdgeS001G017082F02AtanDown q11EdgeS001G017082F02AtanUp q11EdgeS001G017082F02AtanH0 q11EdgeS001G017082F02AtanP6 q11EdgeS001G017082F02AtanSeries
    q11EdgeS001G017082F02AtanDown_exact q11EdgeS001G017082F02AtanUp_exact q11EdgeS001G017082F02AtanH0_exact q11EdgeS001G017082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F02AtanDown = N3.frac (22625955737) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G017082F02AtanUp = N3.frac (11312977869) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G017082F02AtanH0 = N3.frac (116184846418349226084449351692876298502671689291958043321992779671081511066449160682110658430310975947330525801250320258569) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1531cbaec9d4be9e
  have hBridge7 : q11EdgeS001G017082F02AtanP6 = N3.frac (18000443196970357129163450913352071893001178310805643324711604141629150698330480513957220154103006069377428800547621605144481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bb7ead82ea538042
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (22625955737 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22625955737 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G017082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (22625955737 : Int) * (116184846418349226084449351692876298502671689291958043321992779671081511066449160682110658430310975947330525801250320258569 : Int) * (((45 * 2 ^ 440 : Nat) : Int) : Int) = (2628793192371712573994956855421365148137849018162859558264537071471483688308554375354236485380142040929572120088026205427456588960353 : Int) * 1099511627776 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanH0) = N3.frac (2628793192371712573994956855421365148137849018162859558264537071471483688308554375354236485380142040929572120088026205427456588960353) (((45 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22625955737 : Int) * (18000443196970357129163450913352071893001178310805643324711604141629150698330480513957220154103006069377428800547621605144481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (407277231021034072905534632203676200948286460549132914674734273598767042769328091906737073918298934264376055188059487798623918595837497 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanP6) = N3.frac (407277231021034072905534632203676200948286460549132914674734273598767042769328091906737073918298934264376055188059487798623918595837497) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (407277231021034072905534632203676200948286460549132914674734273598767042769328091906737073918298934264376055188059487798623918595837497 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (407277231021034072905534632203676200948286460549132914674734273598767042769328091906737073918298934264376055188059487798623918595837497 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanP6) / (13 : Rat)) = N3.frac (407277231021034072905534632203676200948286460549132914674734273598767042769328091906737073918298934264376055188059487798623918595837497) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : ((2628793192371712573994956855421365148137849018162859558264537071471483688308554375354236485380142040929572120088026205427456588960353 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (407277231021034072905534632203676200948286460549132914674734273598767042769328091906737073918298934264376055188059487798623918595837497 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (41314207540909292161232852665204122581524660339625378395377524648790179875198805949272141412907233195776855365381776943428136082460153140639938198616334434299 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanH0) - ((q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanP6) / (13 : Rat))) = N3.frac (41314207540909292161232852665204122581524660339625378395377524648790179875198805949272141412907233195776855365381776943428136082460153140639938198616334434299) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt37 : ((2628793192371712573994956855421365148137849018162859558264537071471483688308554375354236485380142040929572120088026205427456588960353 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (407277231021034072905534632203676200948286460549132914674734273598767042769328091906737073918298934264376055188059487798623918595837497 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (41314207540909292161269507615996015648086158456523709253462870430239601837519532033896030446756472724048461702034423847511929927427078494541814351289959809029 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanH0) + ((q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanP6) / (13 : Rat))) = N3.frac (41314207540909292161269507615996015648086158456523709253462870430239601837519532033896030446756472724048461702034423847511929927427078494541814351289959809029) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11312977869 : Int) * 1099511627776 - (22625955737 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G017082F02AtanUp - q11EdgeS001G017082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt47 : ((41314207540909292161269507615996015648086158456523709253462870430239601837519532033896030446756472724048461702034423847511929927427078494541814351289959809029 : Int) * 1099511627776 + (1 : Int) * ((585 * 2 ^ 520 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (41314207542735515063204363071354250027515160745386639166921878553492208658900374501105593334526851794340604505162922602217952801820915560314197998194139561989 : Int) * ((585 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanH0) + ((q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G017082F02AtanUp - q11EdgeS001G017082F02AtanDown)) = N3.frac (41314207542735515063204363071354250027515160745386639166921878553492208658900374501105593334526851794340604505162922602217952801820915560314197998194139561989) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G017082F02AtanSeries.lo = N3.frac (41314207540909292161232852665204122581524660339625378395377524648790179875198805949272141412907233195776855365381776943428136082460153140639938198616334434299) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b74733a51026dc3c
  have hBridge52 : q11EdgeS001G017082F02AtanSeries.hi = N3.frac (41314207542735515063204363071354250027515160745386639166921878553492208658900374501105593334526851794340604505162922602217952801820915560314197998194139561989) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08990441ee14c7fc
  have hInt53 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt54 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt55 : (41314207540909292161232852665204122581524660339625378395377524648790179875198805949272141412907233195776855365381776943428136082460153140639938198616334434299 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (41314207540909292161232852665204122581524660339625378395377524648790179875198805949272141412907233195776855365381776943428136082460153140639938198616334434299 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanH0) - ((q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanP6) / (13 : Rat))) = q11EdgeS001G017082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt58 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt59 : (41314207542735515063204363071354250027515160745386639166921878553492208658900374501105593334526851794340604505162922602217952801820915560314197998194139561989 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (41314207542735515063204363071354250027515160745386639166921878553492208658900374501105593334526851794340604505162922602217952801820915560314197998194139561989 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanH0) + ((q11EdgeS001G017082F02AtanDown * q11EdgeS001G017082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G017082F02AtanUp - q11EdgeS001G017082F02AtanDown)) = q11EdgeS001G017082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_881f1cd24b00f9a0 : q11EdgeS001G017082F02AtanShifted.lo = N3.frac (41314207540909292161232852665204122581524660339625378395377524648790179875198805949272141412907233195776855365381776943428136082460153140639938198616334434299) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7a896c73ec20653 : q11EdgeS001G017082F02AtanShifted.hi = N3.frac (41314207542735515063204363071354250027515160745386639166921878553492208658900374501105593334526851794340604505162922602217952801820915560314197998194139561989) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F02AtanShifted_exact : atanS q11EdgeS001G017082F02AtanReduced = q11EdgeS001G017082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G017082F02AtanReduced q11EdgeS001G017082F02AtanRatio q11EdgeS001G017082F02AtanIndex q11EdgeS001G017082F02AtanSeries q11EdgeS001G017082F02AtanShifted
    q11EdgeS001G017082F02AtanIndex_exact q11EdgeS001G017082F02AtanRatio_exact q11EdgeS001G017082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F02AtanSeries.lo = N3.frac (41314207540909292161232852665204122581524660339625378395377524648790179875198805949272141412907233195776855365381776943428136082460153140639938198616334434299) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b74733a51026dc3c
  have hBridge5 : q11EdgeS001G017082F02AtanSeries.hi = N3.frac (41314207542735515063204363071354250027515160745386639166921878553492208658900374501105593334526851794340604505162922602217952801820915560314197998194139561989) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08990441ee14c7fc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt8 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt9 : ((0 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (41314207540909292161232852665204122581524660339625378395377524648790179875198805949272141412907233195776855365381776943428136082460153140639938198616334434299 : Int) * 1) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (41314207540909292161232852665204122581524660339625378395377524648790179875198805949272141412907233195776855365381776943428136082460153140639938198616334434299 : Int) * 1 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G017082F02AtanSeries.lo) = N3.frac (41314207540909292161232852665204122581524660339625378395377524648790179875198805949272141412907233195776855365381776943428136082460153140639938198616334434299) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt13 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt14 : ((0 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (41314207542735515063204363071354250027515160745386639166921878553492208658900374501105593334526851794340604505162922602217952801820915560314197998194139561989 : Int) * 1) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (41314207542735515063204363071354250027515160745386639166921878553492208658900374501105593334526851794340604505162922602217952801820915560314197998194139561989 : Int) * 1 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G017082F02AtanSeries.hi) = N3.frac (41314207542735515063204363071354250027515160745386639166921878553492208658900374501105593334526851794340604505162922602217952801820915560314197998194139561989) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G017082F02AtanShifted.lo = N3.frac (41314207540909292161232852665204122581524660339625378395377524648790179875198805949272141412907233195776855365381776943428136082460153140639938198616334434299) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_881f1cd24b00f9a0
  have hBridge17 : q11EdgeS001G017082F02AtanShifted.hi = N3.frac (41314207542735515063204363071354250027515160745386639166921878553492208658900374501105593334526851794340604505162922602217952801820915560314197998194139561989) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7a896c73ec20653
  have hInt18 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt19 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt20 : (41314207540909292161232852665204122581524660339625378395377524648790179875198805949272141412907233195776855365381776943428136082460153140639938198616334434299 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (41314207540909292161232852665204122581524660339625378395377524648790179875198805949272141412907233195776855365381776943428136082460153140639938198616334434299 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G017082F02AtanSeries.lo) = q11EdgeS001G017082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt23 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt24 : (41314207542735515063204363071354250027515160745386639166921878553492208658900374501105593334526851794340604505162922602217952801820915560314197998194139561989 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (41314207542735515063204363071354250027515160745386639166921878553492208658900374501105593334526851794340604505162922602217952801820915560314197998194139561989 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G017082F02AtanSeries.hi) = q11EdgeS001G017082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G017082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_97160a970db7f58a : q11EdgeS001G017082F02AtanPositive.lo = N3.frac (59371404360939943791319269839901516226140233336020151858586003628300199133124524491612839442511968044568522527144222265187108109847930788954647906960210599633956372132374991) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d8953c5289ddb33 : q11EdgeS001G017082F02AtanPositive.hi = N3.frac (59371404360974776229063625556303401147293331067122481081299491311237089028467179127249976070230677810475676469524145569658011746299095095109920404271371463877766825859634737) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082F02AtanPositive_exact : atanP q11EdgeS001G017082F02AtanMagnitude = q11EdgeS001G017082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G017082F02AtanMagnitude q11EdgeS001G017082F02AtanReduced q11EdgeS001G017082F02AtanShifted q11EdgeS001G017082F02AtanPositive
    q11EdgeS001G017082F02AtanReduced_exact q11EdgeS001G017082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F02AtanMagnitude = N3.frac (6138720313474279682789) (126323733725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt7 : (1 : Int) * 126323733725000000000 < (6138720313474279682789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6012396579749279682788 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G017082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G017082F02AtanShifted.lo = N3.frac (41314207540909292161232852665204122581524660339625378395377524648790179875198805949272141412907233195776855365381776943428136082460153140639938198616334434299) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_881f1cd24b00f9a0
  have hBridge24 : q11EdgeS001G017082F02AtanShifted.hi = N3.frac (41314207542735515063204363071354250027515160745386639166921878553492208658900374501105593334526851794340604505162922602217952801820915560314197998194139561989) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7a896c73ec20653
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt33 : ((157079632679489661923 : Int) * ((585 * 2 ^ 520 : Nat) : Int) - (41314207542735515063204363071354250027515160745386639166921878553492208658900374501105593334526851794340604505162922602217952801820915560314197998194139561989 : Int) * 100000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (59371404360939943791319269839901516226140233336020151858586003628300199133124524491612839442511968044568522527144222265187108109847930788954647906960210599633956372132374991 : Int) * 100000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082F02AtanShifted.hi) = N3.frac (59371404360939943791319269839901516226140233336020151858586003628300199133124524491612839442511968044568522527144222265187108109847930788954647906960210599633956372132374991) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt42 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt43 : ((314159265358979323847 : Int) * ((585 * 2 ^ 520 : Nat) : Int) - (41314207540909292161232852665204122581524660339625378395377524648790179875198805949272141412907233195776855365381776943428136082460153140639938198616334434299 : Int) * 200000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (59371404360974776229063625556303401147293331067122481081299491311237089028467179127249976070230677810475676469524145569658011746299095095109920404271371463877766825859634737 : Int) * 200000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082F02AtanShifted.lo) = N3.frac (59371404360974776229063625556303401147293331067122481081299491311237089028467179127249976070230677810475676469524145569658011746299095095109920404271371463877766825859634737) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G017082F02AtanPositive.lo = N3.frac (59371404360939943791319269839901516226140233336020151858586003628300199133124524491612839442511968044568522527144222265187108109847930788954647906960210599633956372132374991) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97160a970db7f58a
  have hBridge46 : q11EdgeS001G017082F02AtanPositive.hi = N3.frac (59371404360974776229063625556303401147293331067122481081299491311237089028467179127249976070230677810475676469524145569658011746299095095109920404271371463877766825859634737) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d8953c5289ddb33
  have hInt47 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt48 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt49 : (59371404360939943791319269839901516226140233336020151858586003628300199133124524491612839442511968044568522527144222265187108109847930788954647906960210599633956372132374991 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (59371404360939943791319269839901516226140233336020151858586003628300199133124524491612839442511968044568522527144222265187108109847930788954647906960210599633956372132374991 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082F02AtanShifted.hi) = q11EdgeS001G017082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt52 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt53 : (59371404360974776229063625556303401147293331067122481081299491311237089028467179127249976070230677810475676469524145569658011746299095095109920404271371463877766825859634737 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (59371404360974776229063625556303401147293331067122481081299491311237089028467179127249976070230677810475676469524145569658011746299095095109920404271371463877766825859634737 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082F02AtanShifted.lo) = q11EdgeS001G017082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G017082F02AtanValue_exact : atanI q11EdgeS001G017082F02AtanArgument = q11EdgeS001G017082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G017082F02AtanArgument q11EdgeS001G017082F02AtanMagnitude q11EdgeS001G017082F02AtanPositive q11EdgeS001G017082F02AtanValue
    q11EdgeS001G017082F02AtanMagnitude_exact q11EdgeS001G017082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F02AtanArgument = N3.frac (6138720313474279682789) (126323733725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt7 : (0 : Int) * 126323733725000000000 ≤ (6138720313474279682789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6138720313474279682789 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G017082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082F02AtanPositive.lo = N3.frac (59371404360939943791319269839901516226140233336020151858586003628300199133124524491612839442511968044568522527144222265187108109847930788954647906960210599633956372132374991) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97160a970db7f58a
  have hBridge10 : q11EdgeS001G017082F02AtanPositive.hi = N3.frac (59371404360974776229063625556303401147293331067122481081299491311237089028467179127249976070230677810475676469524145569658011746299095095109920404271371463877766825859634737) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d8953c5289ddb33
  have hInt11 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt12 : (1704486063372 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) ≤ (59371404360939943791319269839901516226140233336020151858586003628300199133124524491612839442511968044568522527144222265187108109847930788954647906960210599633956372132374991 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2439993337825631451786781026063414383826794055273854325580726531024053071135590803270999277423413911949137315763169646252892478898011771557640247050698086235230503243350016 rfl
  have hInt13 : (59371404360939943791319269839901516226140233336020151858586003628300199133124524491612839442511968044568522527144222265187108109847930788954647906960210599633956372132374991 : Int) * 1099511627776 < ((1704486063372 : Int)+1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35858676774559228427367538426819495697107917883430003711373782475700712346799101488863260802789664726716236888529283184554949422688847327166303525745001113764769496756649983 rfl
  have hBridge14 : (rdn q11EdgeS001G017082F02AtanPositive.lo) = N3.frac (1704486063372) 1099511627776 := root129_rdn_cert (1704486063372 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt16 : ((1704486063374 : Int)-1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) < (59371404360974776229063625556303401147293331067122481081299491311237089028467179127249976070230677810475676469524145569658011746299095095109920404271371463877766825859634737 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2439993549143507070039573024852405532026428607329670224692606631387767367581170929846635360293075742848947032310832559502444768524432396272761491153986196699720171663654911 rfl
  have hInt17 : (59371404360974776229063625556303401147293331067122481081299491311237089028467179127249976070230677810475676469524145569658011746299095095109920404271371463877766825859634737 : Int) * 1099511627776 ≤ (1704486063374 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35858676563241352809114746428030504548908283331374187812261902375336998050353521362287624719920002895816427171981620271305397133062426702451182281641713003300279828336345088 rfl
  have hBridge18 : (rup q11EdgeS001G017082F02AtanPositive.hi) = N3.frac (1704486063374) 1099511627776 := root129_rup_cert (1704486063374 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G017082F02AtanValue.lo = N3.frac (426121515843) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G017082F02AtanValue.hi = N3.frac (852243031687) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1704486063372 : Int) * 274877906944 = (426121515843 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G017082F02AtanPositive.lo) = q11EdgeS001G017082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1704486063374 : Int) * 549755813888 = (852243031687 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G017082F02AtanPositive.hi) = q11EdgeS001G017082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G017082F02 : EV := ⟨⟨((1675063758691 : Rat) / 549755813888), ((418765939687 : Rat) / 137438953472)⟩, ⟨((3495872645575 : Rat) / 2199023255552), ((3495872645621 : Rat) / 2199023255552)⟩, ⟨((426121515843 : Rat) / 274877906944), ((852243031687 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G017082F02AtU_exact : edge q11EdgeS001G017082F02U q11EdgeS001G017082Y = q11EdgeS001G017082F02 := by
  refine q11Edge082_exact q11EdgeS001G017082F02U q11EdgeS001G017082Y q11EdgeS001G017082F02LogArgument q11EdgeS001G017082F02AtanArgument q11EdgeS001G017082F02LogValue q11EdgeS001G017082F02AtanValue q11EdgeS001G017082F02
    q11EdgeS001G017082F02LogArgument_exact q11EdgeS001G017082F02AtanArgument_exact q11EdgeS001G017082F02LogValue_exact q11EdgeS001G017082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082F02U = N3.frac (6138720313474279682789) (1252434383128044805000) := rfl
  have hBridge5 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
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
  have hInt17 : 0 < (1252434383128044805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1252434383128044804999 rfl
  have hInt18 : (0 : Int) * 1252434383128044805000 ≤ (6138720313474279682789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6138720313474279682789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G017082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250486876625608961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250486876625608960 rfl
  have hInt22 : (0 : Int) * 250486876625608961 ≤ (25264746745000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25264746745000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G017082F02LogValue.lo = N3.frac (3495872645575) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G017082F02LogValue.hi = N3.frac (3495872645621) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3495872645575 : Int) * (2199023255552 : Int) = (3495872645575 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F02LogValue.lo) = N3.frac (3495872645575) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3495872645621 : Int) * (2199023255552 : Int) = (3495872645621 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F02LogValue.hi) = N3.frac (3495872645621) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G017082F02AtanValue.lo = N3.frac (426121515843) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G017082F02AtanValue.hi = N3.frac (852243031687) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3495872645575 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1296849390023 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F02LogValue.lo) - (1 : Rat)) = N3.frac (1296849390023) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2754132334551493948363621007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6138720313474279682789 : Int) * (1296849390023 : Int) * (2754132334551493948363621007360000 : Int) = (7960995694050918954524216581414147 : Int) * 1252434383128044805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F02LogValue.lo) - (1 : Rat))) = N3.frac (7960995694050918954524216581414147) (2754132334551493948363621007360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075832943184177323579539456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25264746745000000 : Int) * (426121515843 : Int) * (1075832943184177323579539456 : Int) = (168216440318264065328671875 : Int) * 250486876625608961 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G017082Y * q11EdgeS001G017082F02AtanValue.lo) = N3.frac (168216440318264065328671875) (1075832943184177323579539456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2754132334551493948363621007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075832943184177323579539456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2754132334551493948363621007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7960995694050918954524216581414147 : Int) * 1075832943184177323579539456 + (168216440318264065328671875 : Int) * 2754132334551493948363621007360000) * (2754132334551493948363621007360000 : Int) = (8391629781265674961765616581414147 : Int) * 2754132334551493948363621007360000 * 1075832943184177323579539456 := rfl
  have hBridge57 : ((q11EdgeS001G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F02AtanValue.lo)) = N3.frac (8391629781265674961765616581414147) (2754132334551493948363621007360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3495872645621 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1296849390069 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F02LogValue.hi) - (1 : Rat)) = N3.frac (1296849390069) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2754132334551493948363621007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6138720313474279682789 : Int) * (1296849390069 : Int) * (2754132334551493948363621007360000 : Int) = (7960995694333300088944033446822441 : Int) * 1252434383128044805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F02LogValue.hi) - (1 : Rat))) = N3.frac (7960995694333300088944033446822441) (2754132334551493948363621007360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2151665886368354647159078912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25264746745000000 : Int) * (852243031687 : Int) * (2151665886368354647159078912 : Int) = (336432880636922892325234375 : Int) * 250486876625608961 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G017082Y * q11EdgeS001G017082F02AtanValue.hi) = N3.frac (336432880636922892325234375) (2151665886368354647159078912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2754132334551493948363621007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2151665886368354647159078912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2754132334551493948363621007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7960995694333300088944033446822441 : Int) * 2151665886368354647159078912 + (336432880636922892325234375 : Int) * 2754132334551493948363621007360000) * (2754132334551493948363621007360000 : Int) = (8391629781548561391120333446822441 : Int) * 2754132334551493948363621007360000 * 2151665886368354647159078912 := rfl
  have hBridge77 : ((q11EdgeS001G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F02AtanValue.hi)) = N3.frac (8391629781548561391120333446822441) (2754132334551493948363621007360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2754132334551493948363621007360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3350127517382 : Int) * 2754132334551493948363621007360000 ≤ (8391629781265674961765616581414147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 492825055625103628066446033027072 rfl
  have hInt80 : (8391629781265674961765616581414147 : Int) * 1099511627776 < ((3350127517382 : Int)+1) * 2754132334551493948363621007360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2261307278926390320297174974332927 rfl
  have hBridge81 : (rdn ((q11EdgeS001G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F02AtanValue.lo))) = N3.frac (3350127517382) 1099511627776 := root129_rdn_cert (3350127517382 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2754132334551493948363621007360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3350127517496 : Int)-1) * 2754132334551493948363621007360000 < (8391629781548561391120333446822441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312789666851457451650914992521215 rfl
  have hInt84 : (8391629781548561391120333446822441 : Int) * 1099511627776 ≤ (3350127517496 : Int) * 2754132334551493948363621007360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2441342667700036496712706014838784 rfl
  have hBridge85 : (rup ((q11EdgeS001G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F02AtanValue.hi))) = N3.frac (3350127517496) 1099511627776 := root129_rup_cert (3350127517496 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G017082F02.g.lo = N3.frac (1675063758691) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3350127517382 : Int) * 549755813888 = (1675063758691 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F02AtanValue.lo))) = q11EdgeS001G017082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G017082F02.g.hi = N3.frac (418765939687) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3350127517496 : Int) * 137438953472 = (418765939687 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G017082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082F02AtanValue.hi))) = q11EdgeS001G017082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G017082F02.l.lo = N3.frac (3495872645575) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3495872645575 : Int) * 2199023255552 = (3495872645575 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F02LogValue.lo) = q11EdgeS001G017082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G017082F02.l.hi = N3.frac (3495872645621) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3495872645621 : Int) * 2199023255552 = (3495872645621 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082F02LogValue.hi) = q11EdgeS001G017082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G017082F02.a.lo = N3.frac (426121515843) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (426121515843 : Int) * 274877906944 = (426121515843 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G017082F02AtanValue.lo = q11EdgeS001G017082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G017082F02.a.hi = N3.frac (852243031687) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (852243031687 : Int) * 549755813888 = (852243031687 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G017082F02AtanValue.hi = q11EdgeS001G017082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G017082F02_exact : edge (q11EdgeS001G017082X + frequencyEdge 2) q11EdgeS001G017082Y = q11EdgeS001G017082F02 := by
  rw [q11EdgeS001G017082F02U_exact]
  exact q11EdgeS001G017082F02AtU_exact

end Li2Lean.P0.Q11Data
end
