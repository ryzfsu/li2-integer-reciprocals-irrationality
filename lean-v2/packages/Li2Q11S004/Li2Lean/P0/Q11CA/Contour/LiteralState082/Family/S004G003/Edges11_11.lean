/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G003.Coordinates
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
def q11EdgeS004G003082F02U : Rat := ((1016417909250012351709 : Rat) / 214953574453150205000)
def q11EdgeS004G003082F02LogArgument : Rat := ((1048788974202119342567074888969064715220681 : Rat) / 46205039170185988452510448291542025000000)
def q11EdgeS004G003082F02AtanArgument : Rat := ((1016417909250012351709 : Rat) / 125234212410000000000)
theorem q11EdgeS004G003082F02U_exact : q11EdgeS004G003082X + frequencyEdge 2 = q11EdgeS004G003082F02U := by
  have hBridge1 : q11EdgeS004G003082X = N3.frac (479033973117136839209) (214953574453150205000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479033973117136839209 : Int) * 2 + (5 : Int) * 214953574453150205000) * (214953574453150205000 : Int) = (1016417909250012351709 : Int) * 214953574453150205000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G003082X + frequencyEdge 2) = N3.frac (1016417909250012351709) (214953574453150205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G003082F02U = N3.frac (1016417909250012351709) (214953574453150205000) := rfl
  have hInt9 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1016417909250012351709 : Int) * 214953574453150205000 = (1016417909250012351709 : Int) * 214953574453150205000 := rfl
  have hBridge12 : (q11EdgeS004G003082X + frequencyEdge 2) = q11EdgeS004G003082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G003082F02LogArgument_exact : q11EdgeS004G003082F02U ^ 2 + q11EdgeS004G003082Y ^ 2 = q11EdgeS004G003082F02LogArgument := by
  have hBridge1 : q11EdgeS004G003082F02U = N3.frac (1016417909250012351709) (214953574453150205000) := rfl
  have hInt2 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1016417909250012351709 : Int) * (1016417909250012351709 : Int) * (46205039170185988452510448291542025000000 : Int) = (1033105366244166344558974888969064715220681 : Int) * 214953574453150205000 * 214953574453150205000 := rfl
  have hBridge6 : (q11EdgeS004G003082F02U * q11EdgeS004G003082F02U) = N3.frac (1033105366244166344558974888969064715220681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F02U ^ 2) = (q11EdgeS004G003082F02U * q11EdgeS004G003082F02U) := pow_two q11EdgeS004G003082F02U
  have hBridge8 : (q11EdgeS004G003082F02U ^ 2) = N3.frac (1033105366244166344558974888969064715220681) (46205039170185988452510448291542025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
  have hInt10 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1848201566807439538100417931661681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25046842482000000 : Int) * (25046842482000000 : Int) * (1848201566807439538100417931661681 : Int) = (627344318318119920324000000000000 : Int) * 42990714890630041 * 42990714890630041 := rfl
  have hBridge14 : (q11EdgeS004G003082Y * q11EdgeS004G003082Y) = N3.frac (627344318318119920324000000000000) (1848201566807439538100417931661681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G003082Y ^ 2) = (q11EdgeS004G003082Y * q11EdgeS004G003082Y) := pow_two q11EdgeS004G003082Y
  have hBridge16 : (q11EdgeS004G003082Y ^ 2) = N3.frac (627344318318119920324000000000000) (1848201566807439538100417931661681) := hBridge15.trans hBridge14
  have hInt17 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1848201566807439538100417931661681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1033105366244166344558974888969064715220681 : Int) * 1848201566807439538100417931661681 + (627344318318119920324000000000000 : Int) * 46205039170185988452510448291542025000000) * (46205039170185988452510448291542025000000 : Int) = (1048788974202119342567074888969064715220681 : Int) * 46205039170185988452510448291542025000000 * 1848201566807439538100417931661681 := rfl
  have hBridge21 : ((q11EdgeS004G003082F02U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = N3.frac (1048788974202119342567074888969064715220681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G003082F02LogArgument = N3.frac (1048788974202119342567074888969064715220681) (46205039170185988452510448291542025000000) := rfl
  have hInt23 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1048788974202119342567074888969064715220681 : Int) * 46205039170185988452510448291542025000000 = (1048788974202119342567074888969064715220681 : Int) * 46205039170185988452510448291542025000000 := rfl
  have hBridge26 : ((q11EdgeS004G003082F02U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = q11EdgeS004G003082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G003082F02AtanArgument_exact : q11EdgeS004G003082F02U / q11EdgeS004G003082Y = q11EdgeS004G003082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G003082F02U = N3.frac (1016417909250012351709) (214953574453150205000) := rfl
  have hBridge2 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25046842482000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1016417909250012351709 : Int) * 42990714890630041 * (125234212410000000000 : Int) = (1016417909250012351709 : Int) * 214953574453150205000 * (25046842482000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G003082F02U / q11EdgeS004G003082Y) = N3.frac (1016417909250012351709) (125234212410000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G003082F02AtanArgument = N3.frac (1016417909250012351709) (125234212410000000000) := rfl
  have hInt10 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016417909250012351709 : Int) * 125234212410000000000 = (1016417909250012351709 : Int) * 125234212410000000000 := rfl
  have hBridge13 : (q11EdgeS004G003082F02U / q11EdgeS004G003082Y) = q11EdgeS004G003082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G003082F02LogK : Int := 5
def q11EdgeS004G003082F02LogDown : Rat := ((389958708011 : Rat) / 549755813888)
def q11EdgeS004G003082F02LogUp : Rat := ((779917416023 : Rat) / 1099511627776)
def q11EdgeS004G003082F02LogY : Rat := ((-159797105877 : Rat) / 939714521899)
theorem q11EdgeS004G003082F02LogK_exact : logRed q11EdgeS004G003082F02LogArgument = q11EdgeS004G003082F02LogK := by
  have hBridge1 : q11EdgeS004G003082F02LogArgument = N3.frac (1048788974202119342567074888969064715220681) (46205039170185988452510448291542025000000) := rfl
  have hInt2 : (46205039170185988452510448291542025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6969743921433932749625865592948956969721 : Int) * 1048788974202119342567074888969064715220681 + (-158203319574909625727224549602848752412142 : Int) * 46205039170185988452510448291542025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G003082F02LogArgument.num = (1048788974202119342567074888969064715220681 : Int) ∧ q11EdgeS004G003082F02LogArgument.den = (46205039170185988452510448291542025000000 : Nat) := N3.canonical hInt2 (6969743921433932749625865592948956969721) (-158203319574909625727224549602848752412142) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1048788974202119342567074888969064715220681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1048788974202119342567074888969064715220681 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1048788974202119342567074888969064715220681 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 46205039170185988452510448291542025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (46205039170185988452510448291542025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 46205039170185988452510448291542025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (739280626722975815240167172664672400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1048788974202119342567074888969064715220681 : Int) * 1 * (739280626722975815240167172664672400000000 : Int) = (1048788974202119342567074888969064715220681 : Int) * 46205039170185988452510448291542025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G003082F02LogArgument / pow2z (4 : Int)) = N3.frac (1048788974202119342567074888969064715220681) (739280626722975815240167172664672400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (739280626722975815240167172664672400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 739280626722975815240167172664672399999999 rfl
  have hInt41 : (4 : Int) * 739280626722975815240167172664672400000000 < (1048788974202119342567074888969064715220681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189244415714454766740555976248504545662042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G003082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (139 : Int) - 135 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G003082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G003082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1048788974202119342567074888969064715220681 : Int) - (Nat.log2 46205039170185988452510448291542025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G003082F02LogArgument (4) he hBridge42
theorem q11EdgeS004G003082F02LogDown_exact : rdn (q11EdgeS004G003082F02LogArgument / pow2z q11EdgeS004G003082F02LogK) = q11EdgeS004G003082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G003082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G003082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F02LogArgument = N3.frac (1048788974202119342567074888969064715220681) (46205039170185988452510448291542025000000) := rfl
  have hInt10 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1478561253445951630480334345329344800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1048788974202119342567074888969064715220681 : Int) * 1 * (1478561253445951630480334345329344800000000 : Int) = (1048788974202119342567074888969064715220681 : Int) * 46205039170185988452510448291542025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F02LogArgument / pow2z q11EdgeS004G003082F02LogK) = N3.frac (1048788974202119342567074888969064715220681) (1478561253445951630480334345329344800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1478561253445951630480334345329344800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (779917416022 : Int) * 1478561253445951630480334345329344800000000 ≤ (1048788974202119342567074888969064715220681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 677470293919340337389190554294463769235456 rfl
  have hInt18 : (1048788974202119342567074888969064715220681 : Int) * 1099511627776 < ((779917416022 : Int)+1) * 1478561253445951630480334345329344800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 801090959526611293091143791034881030764543 rfl
  have hBridge19 : (rdn (q11EdgeS004G003082F02LogArgument / pow2z q11EdgeS004G003082F02LogK)) = N3.frac (779917416022) 1099511627776 := root129_rdn_cert (779917416022 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082F02LogDown = N3.frac (389958708011) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (779917416022 : Int) * 549755813888 = (389958708011 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G003082F02LogArgument / pow2z q11EdgeS004G003082F02LogK)) = q11EdgeS004G003082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082F02LogUp_exact : rup (q11EdgeS004G003082F02LogArgument / pow2z q11EdgeS004G003082F02LogK) = q11EdgeS004G003082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G003082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G003082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F02LogArgument = N3.frac (1048788974202119342567074888969064715220681) (46205039170185988452510448291542025000000) := rfl
  have hInt10 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1478561253445951630480334345329344800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1048788974202119342567074888969064715220681 : Int) * 1 * (1478561253445951630480334345329344800000000 : Int) = (1048788974202119342567074888969064715220681 : Int) * 46205039170185988452510448291542025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F02LogArgument / pow2z q11EdgeS004G003082F02LogK) = N3.frac (1048788974202119342567074888969064715220681) (1478561253445951630480334345329344800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1478561253445951630480334345329344800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((779917416023 : Int)-1) * 1478561253445951630480334345329344800000000 < (1048788974202119342567074888969064715220681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 677470293919340337389190554294463769235455 rfl
  have hInt18 : (1048788974202119342567074888969064715220681 : Int) * 1099511627776 ≤ (779917416023 : Int) * 1478561253445951630480334345329344800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 801090959526611293091143791034881030764544 rfl
  have hBridge19 : (rup (q11EdgeS004G003082F02LogArgument / pow2z q11EdgeS004G003082F02LogK)) = N3.frac (779917416023) 1099511627776 := root129_rup_cert (779917416023 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082F02LogUp = N3.frac (779917416023) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (779917416023 : Int) * 1099511627776 = (779917416023 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G003082F02LogArgument / pow2z q11EdgeS004G003082F02LogK)) = q11EdgeS004G003082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082F02LogY_exact : logCoordinate q11EdgeS004G003082F02LogDown = q11EdgeS004G003082F02LogY := by
  have hBridge1 : q11EdgeS004G003082F02LogDown = N3.frac (389958708011) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((389958708011 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-159797105877 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G003082F02LogDown - (1 : Rat)) = N3.frac (-159797105877) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((389958708011 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (939714521899 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G003082F02LogDown + (1 : Rat)) = N3.frac (939714521899) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-159797105877 : Int) * 549755813888 * (939714521899 : Int) = (-159797105877 : Int) * 549755813888 * (939714521899 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G003082F02LogDown - (1 : Rat)) / (q11EdgeS004G003082F02LogDown + (1 : Rat))) = N3.frac (-159797105877) (939714521899) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G003082F02LogDown = ((q11EdgeS004G003082F02LogDown - (1 : Rat)) / (q11EdgeS004G003082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G003082F02LogDown = N3.frac (-159797105877) (939714521899) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G003082F02LogY = N3.frac (-159797105877) (939714521899) := rfl
  have hInt23 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-159797105877 : Int) * 939714521899 = (-159797105877 : Int) * 939714521899 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G003082F02LogDown = q11EdgeS004G003082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G003082F02LogH0 : Rat := ((208765922802734254096850060941138516936096277977880190407829683028281993817059367606247915332852988910749545423576898838572 : Rat) / 206737905657900760038848072477847652094603119068819049900284379866548548517509984604817474179378081638467310204945033935385)
def q11EdgeS004G003082F02LogH1 : Rat := ((238262150900121015862146708726255476844361410602874530322543044238334252191903247669668935166820609 : Rat) / 702343375511669572929809989709984050003594585904102485314186298570740385038365766787405639285045155)
def q11EdgeS004G003082F02LogH2 : Rat := ((54143642178640341639191927682572025495741526740928743692761904431928896352 : Rat) / 265116256770374930778772987095297776187625086782689498849451630324902161385)
def q11EdgeS004G003082F02LogH3 : Rat := ((8775294902864963084591077908903408089876913577735 : Rat) / 60044672211278693995261323193127318752092035074877)
def q11EdgeS004G003082F02LogH4 : Rat := ((9943513244766513987680372 : Rat) / 87423274884118748906053899)
def q11EdgeS004G003082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082F02LogP1 : Rat := ((25535115046665147939129 : Rat) / 883063382667866150566201)
def q11EdgeS004G003082F02LogP2 : Rat := ((652042100446424840412980061850795555889278641 : Rat) / 779800937808814207730666534975679464312883572401)
def q11EdgeS004G003082F02LogP3 : Rat := ((16649970050168650718674919924540946607659676553374398112967587843689 : Rat) / 688613653949025794230579187260513704383441783851141555453121117727018601)
def q11EdgeS004G003082F02LogP4 : Rat := ((425158900754585581069383911712399958105840776433023672910904362733300857629298011338806881 : Rat) / 608089502607506123748753237844142034635146827622599554384576881879428904795121876006411808904801)
def q11EdgeS004G003082F02LogP5 : Rat := ((10856481443882032591298741536162399459831435788263910932323655538032910636198261674667101999604416997078874346649 : Rat) / 536981573137404571529475512929474421024943166412517012728011376276749476668857102869655777089293718541473532999857231001)
def q11EdgeS004G003082F02LogP6 : Rat := ((277221502671513061329725227924419609016553620248847204599074500232346094101897942116081771331672521672338615316712851665590728697128721 : Rat) / 474188764405028647813340875005448437856822086879615273571615666935512460987697824091416384325404343258376497979555268468311760658350680199997201)
theorem q11EdgeS004G003082F02LogH6_exact : hsum (q11EdgeS004G003082F02LogY ^ 2) 6 0 = q11EdgeS004G003082F02LogH6 := by
  have hBridge1 : q11EdgeS004G003082F02LogY = N3.frac (-159797105877) (939714521899) := rfl
  have hInt2 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-159797105877 : Int) * (-159797105877 : Int) * (883063382667866150566201 : Int) = (25535115046665147939129 : Int) * 939714521899 * 939714521899 := rfl
  have hBridge6 : (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) = N3.frac (25535115046665147939129) (883063382667866150566201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F02LogY ^ 2) = (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) := pow_two q11EdgeS004G003082F02LogY
  have hBridge8 : (q11EdgeS004G003082F02LogY ^ 2) = N3.frac (25535115046665147939129) (883063382667866150566201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G003082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G003082F02LogH5_exact : hsum (q11EdgeS004G003082F02LogY ^ 2) 5 1 = q11EdgeS004G003082F02LogH5 := by
  have hBridge1 : q11EdgeS004G003082F02LogY = N3.frac (-159797105877) (939714521899) := rfl
  have hInt2 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-159797105877 : Int) * (-159797105877 : Int) * (883063382667866150566201 : Int) = (25535115046665147939129 : Int) * 939714521899 * 939714521899 := rfl
  have hBridge6 : (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) = N3.frac (25535115046665147939129) (883063382667866150566201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F02LogY ^ 2) = (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) := pow_two q11EdgeS004G003082F02LogY
  have hBridge8 : (q11EdgeS004G003082F02LogY ^ 2) = N3.frac (25535115046665147939129) (883063382667866150566201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25535115046665147939129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 883063382667866150566201 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G003082F02LogY ^ 2) * q11EdgeS004G003082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082F02LogY ^ 2) * q11EdgeS004G003082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082F02LogY ^ 2) * q11EdgeS004G003082F02LogH6)) = q11EdgeS004G003082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F02LogY ^ 2) 5 0 q11EdgeS004G003082F02LogH6 q11EdgeS004G003082F02LogH5 q11EdgeS004G003082F02LogH6_exact hBridge32
theorem q11EdgeS004G003082F02LogH4_exact : hsum (q11EdgeS004G003082F02LogY ^ 2) 4 2 = q11EdgeS004G003082F02LogH4 := by
  have hBridge1 : q11EdgeS004G003082F02LogY = N3.frac (-159797105877) (939714521899) := rfl
  have hInt2 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-159797105877 : Int) * (-159797105877 : Int) * (883063382667866150566201 : Int) = (25535115046665147939129 : Int) * 939714521899 * 939714521899 := rfl
  have hBridge6 : (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) = N3.frac (25535115046665147939129) (883063382667866150566201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F02LogY ^ 2) = (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) := pow_two q11EdgeS004G003082F02LogY
  have hBridge8 : (q11EdgeS004G003082F02LogY ^ 2) = N3.frac (25535115046665147939129) (883063382667866150566201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F02LogH4 = N3.frac (9943513244766513987680372) (87423274884118748906053899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9713697209346527656228211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25535115046665147939129 : Int) * (1 : Int) * (9713697209346527656228211 : Int) = (25535115046665147939129 : Int) * 883063382667866150566201 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G003082F02LogY ^ 2) * q11EdgeS004G003082F02LogH5) = N3.frac (25535115046665147939129) (9713697209346527656228211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9713697209346527656228211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (87423274884118748906053899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9713697209346527656228211 + (25535115046665147939129 : Int) * 9) * (87423274884118748906053899 : Int) = (9943513244766513987680372 : Int) * 9 * 9713697209346527656228211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082F02LogY ^ 2) * q11EdgeS004G003082F02LogH5)) = N3.frac (9943513244766513987680372) (87423274884118748906053899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87423274884118748906053899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87423274884118748906053899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9943513244766513987680372 : Int) * 87423274884118748906053899 = (9943513244766513987680372 : Int) * 87423274884118748906053899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082F02LogY ^ 2) * q11EdgeS004G003082F02LogH5)) = q11EdgeS004G003082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F02LogY ^ 2) 4 1 q11EdgeS004G003082F02LogH5 q11EdgeS004G003082F02LogH4 q11EdgeS004G003082F02LogH5_exact hBridge32
theorem q11EdgeS004G003082F02LogH3_exact : hsum (q11EdgeS004G003082F02LogY ^ 2) 3 3 = q11EdgeS004G003082F02LogH3 := by
  have hBridge1 : q11EdgeS004G003082F02LogY = N3.frac (-159797105877) (939714521899) := rfl
  have hInt2 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-159797105877 : Int) * (-159797105877 : Int) * (883063382667866150566201 : Int) = (25535115046665147939129 : Int) * 939714521899 * 939714521899 := rfl
  have hBridge6 : (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) = N3.frac (25535115046665147939129) (883063382667866150566201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F02LogY ^ 2) = (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) := pow_two q11EdgeS004G003082F02LogY
  have hBridge8 : (q11EdgeS004G003082F02LogY ^ 2) = N3.frac (25535115046665147939129) (883063382667866150566201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F02LogH3 = N3.frac (8775294902864963084591077908903408089876913577735) (60044672211278693995261323193127318752092035074877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F02LogH4 = N3.frac (9943513244766513987680372) (87423274884118748906053899) := rfl
  have hInt19 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (87423274884118748906053899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8577810315896956285037331884732474107441719296411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25535115046665147939129 : Int) * (9943513244766513987680372 : Int) * (8577810315896956285037331884732474107441719296411 : Int) = (28212083852572399936249432024419140347884897332 : Int) * 883063382667866150566201 * 87423274884118748906053899 := rfl
  have hBridge23 : ((q11EdgeS004G003082F02LogY ^ 2) * q11EdgeS004G003082F02LogH4) = N3.frac (28212083852572399936249432024419140347884897332) (8577810315896956285037331884732474107441719296411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8577810315896956285037331884732474107441719296411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (60044672211278693995261323193127318752092035074877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8577810315896956285037331884732474107441719296411 + (28212083852572399936249432024419140347884897332 : Int) * 7) * (60044672211278693995261323193127318752092035074877 : Int) = (8775294902864963084591077908903408089876913577735 : Int) * 7 * 8577810315896956285037331884732474107441719296411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082F02LogY ^ 2) * q11EdgeS004G003082F02LogH4)) = N3.frac (8775294902864963084591077908903408089876913577735) (60044672211278693995261323193127318752092035074877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60044672211278693995261323193127318752092035074877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60044672211278693995261323193127318752092035074877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8775294902864963084591077908903408089876913577735 : Int) * 60044672211278693995261323193127318752092035074877 = (8775294902864963084591077908903408089876913577735 : Int) * 60044672211278693995261323193127318752092035074877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082F02LogY ^ 2) * q11EdgeS004G003082F02LogH4)) = q11EdgeS004G003082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F02LogY ^ 2) 3 2 q11EdgeS004G003082F02LogH4 q11EdgeS004G003082F02LogH3 q11EdgeS004G003082F02LogH4_exact hBridge32
theorem q11EdgeS004G003082F02LogH2_exact : hsum (q11EdgeS004G003082F02LogY ^ 2) 2 4 = q11EdgeS004G003082F02LogH2 := by
  have hBridge1 : q11EdgeS004G003082F02LogY = N3.frac (-159797105877) (939714521899) := rfl
  have hInt2 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-159797105877 : Int) * (-159797105877 : Int) * (883063382667866150566201 : Int) = (25535115046665147939129 : Int) * 939714521899 * 939714521899 := rfl
  have hBridge6 : (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) = N3.frac (25535115046665147939129) (883063382667866150566201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F02LogY ^ 2) = (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) := pow_two q11EdgeS004G003082F02LogY
  have hBridge8 : (q11EdgeS004G003082F02LogY ^ 2) = N3.frac (25535115046665147939129) (883063382667866150566201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F02LogH2 = N3.frac (54143642178640341639191927682572025495741526740928743692761904431928896352) (265116256770374930778772987095297776187625086782689498849451630324902161385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F02LogH3 = N3.frac (8775294902864963084591077908903408089876913577735) (60044672211278693995261323193127318752092035074877) := rfl
  have hInt19 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60044672211278693995261323193127318752092035074877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53023251354074986155754597419059555237525017356537899769890326064980432277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25535115046665147939129 : Int) * (8775294902864963084591077908903408089876913577735 : Int) * (53023251354074986155754597419059555237525017356537899769890326064980432277 : Int) = (224078164913071096687466052702494051643301876878168784574315673389692815 : Int) * 883063382667866150566201 * 60044672211278693995261323193127318752092035074877 := rfl
  have hBridge23 : ((q11EdgeS004G003082F02LogY ^ 2) * q11EdgeS004G003082F02LogH3) = N3.frac (224078164913071096687466052702494051643301876878168784574315673389692815) (53023251354074986155754597419059555237525017356537899769890326064980432277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53023251354074986155754597419059555237525017356537899769890326064980432277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (265116256770374930778772987095297776187625086782689498849451630324902161385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53023251354074986155754597419059555237525017356537899769890326064980432277 + (224078164913071096687466052702494051643301876878168784574315673389692815 : Int) * 5) * (265116256770374930778772987095297776187625086782689498849451630324902161385 : Int) = (54143642178640341639191927682572025495741526740928743692761904431928896352 : Int) * 5 * 53023251354074986155754597419059555237525017356537899769890326064980432277 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082F02LogY ^ 2) * q11EdgeS004G003082F02LogH3)) = N3.frac (54143642178640341639191927682572025495741526740928743692761904431928896352) (265116256770374930778772987095297776187625086782689498849451630324902161385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (265116256770374930778772987095297776187625086782689498849451630324902161385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (265116256770374930778772987095297776187625086782689498849451630324902161385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54143642178640341639191927682572025495741526740928743692761904431928896352 : Int) * 265116256770374930778772987095297776187625086782689498849451630324902161385 = (54143642178640341639191927682572025495741526740928743692761904431928896352 : Int) * 265116256770374930778772987095297776187625086782689498849451630324902161385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082F02LogY ^ 2) * q11EdgeS004G003082F02LogH3)) = q11EdgeS004G003082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F02LogY ^ 2) 2 3 q11EdgeS004G003082F02LogH3 q11EdgeS004G003082F02LogH2 q11EdgeS004G003082F02LogH3_exact hBridge32
theorem q11EdgeS004G003082F02LogH1_exact : hsum (q11EdgeS004G003082F02LogY ^ 2) 1 5 = q11EdgeS004G003082F02LogH1 := by
  have hBridge1 : q11EdgeS004G003082F02LogY = N3.frac (-159797105877) (939714521899) := rfl
  have hInt2 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-159797105877 : Int) * (-159797105877 : Int) * (883063382667866150566201 : Int) = (25535115046665147939129 : Int) * 939714521899 * 939714521899 := rfl
  have hBridge6 : (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) = N3.frac (25535115046665147939129) (883063382667866150566201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F02LogY ^ 2) = (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) := pow_two q11EdgeS004G003082F02LogY
  have hBridge8 : (q11EdgeS004G003082F02LogY ^ 2) = N3.frac (25535115046665147939129) (883063382667866150566201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F02LogH1 = N3.frac (238262150900121015862146708726255476844361410602874530322543044238334252191903247669668935166820609) (702343375511669572929809989709984050003594585904102485314186298570740385038365766787405639285045155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F02LogH2 = N3.frac (54143642178640341639191927682572025495741526740928743692761904431928896352) (265116256770374930778772987095297776187625086782689498849451630324902161385) := rfl
  have hInt19 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (265116256770374930778772987095297776187625086782689498849451630324902161385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (234114458503889857643269996569994683334531528634700828438062099523580128346121922262468546428348385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25535115046665147939129 : Int) * (54143642178640341639191927682572025495741526740928743692761904431928896352 : Int) * (234114458503889857643269996569994683334531528634700828438062099523580128346121922262468546428348385 : Int) = (1382564132077052739625570718753597836609960656057900628160314904918041281927108469066796246157408 : Int) * 883063382667866150566201 * 265116256770374930778772987095297776187625086782689498849451630324902161385 := rfl
  have hBridge23 : ((q11EdgeS004G003082F02LogY ^ 2) * q11EdgeS004G003082F02LogH2) = N3.frac (1382564132077052739625570718753597836609960656057900628160314904918041281927108469066796246157408) (234114458503889857643269996569994683334531528634700828438062099523580128346121922262468546428348385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (234114458503889857643269996569994683334531528634700828438062099523580128346121922262468546428348385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (702343375511669572929809989709984050003594585904102485314186298570740385038365766787405639285045155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 234114458503889857643269996569994683334531528634700828438062099523580128346121922262468546428348385 + (1382564132077052739625570718753597836609960656057900628160314904918041281927108469066796246157408 : Int) * 3) * (702343375511669572929809989709984050003594585904102485314186298570740385038365766787405639285045155 : Int) = (238262150900121015862146708726255476844361410602874530322543044238334252191903247669668935166820609 : Int) * 3 * 234114458503889857643269996569994683334531528634700828438062099523580128346121922262468546428348385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082F02LogY ^ 2) * q11EdgeS004G003082F02LogH2)) = N3.frac (238262150900121015862146708726255476844361410602874530322543044238334252191903247669668935166820609) (702343375511669572929809989709984050003594585904102485314186298570740385038365766787405639285045155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (702343375511669572929809989709984050003594585904102485314186298570740385038365766787405639285045155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (702343375511669572929809989709984050003594585904102485314186298570740385038365766787405639285045155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (238262150900121015862146708726255476844361410602874530322543044238334252191903247669668935166820609 : Int) * 702343375511669572929809989709984050003594585904102485314186298570740385038365766787405639285045155 = (238262150900121015862146708726255476844361410602874530322543044238334252191903247669668935166820609 : Int) * 702343375511669572929809989709984050003594585904102485314186298570740385038365766787405639285045155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082F02LogY ^ 2) * q11EdgeS004G003082F02LogH2)) = q11EdgeS004G003082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F02LogY ^ 2) 1 4 q11EdgeS004G003082F02LogH2 q11EdgeS004G003082F02LogH1 q11EdgeS004G003082F02LogH2_exact hBridge32
theorem q11EdgeS004G003082F02LogH0_exact : hsum (q11EdgeS004G003082F02LogY ^ 2) 0 6 = q11EdgeS004G003082F02LogH0 := by
  have hBridge1 : q11EdgeS004G003082F02LogY = N3.frac (-159797105877) (939714521899) := rfl
  have hInt2 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-159797105877 : Int) * (-159797105877 : Int) * (883063382667866150566201 : Int) = (25535115046665147939129 : Int) * 939714521899 * 939714521899 := rfl
  have hBridge6 : (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) = N3.frac (25535115046665147939129) (883063382667866150566201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F02LogY ^ 2) = (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) := pow_two q11EdgeS004G003082F02LogY
  have hBridge8 : (q11EdgeS004G003082F02LogY ^ 2) = N3.frac (25535115046665147939129) (883063382667866150566201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F02LogH0 = N3.frac (208765922802734254096850060941138516936096277977880190407829683028281993817059367606247915332852988910749545423576898838572) (206737905657900760038848072477847652094603119068819049900284379866548548517509984604817474179378081638467310204945033935385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F02LogH1 = N3.frac (238262150900121015862146708726255476844361410602874530322543044238334252191903247669668935166820609) (702343375511669572929809989709984050003594585904102485314186298570740385038365766787405639285045155) := rfl
  have hInt19 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (702343375511669572929809989709984050003594585904102485314186298570740385038365766787405639285045155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (206737905657900760038848072477847652094603119068819049900284379866548548517509984604817474179378081638467310204945033935385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25535115046665147939129 : Int) * (238262150900121015862146708726255476844361410602874530322543044238334252191903247669668935166820609 : Int) * (206737905657900760038848072477847652094603119068819049900284379866548548517509984604817474179378081638467310204945033935385 : Int) = (2028017144833494058001988463290864841493158909061140507545303161733445299549383001430441153474907272282235218631864903187 : Int) * 883063382667866150566201 * 702343375511669572929809989709984050003594585904102485314186298570740385038365766787405639285045155 := rfl
  have hBridge23 : ((q11EdgeS004G003082F02LogY ^ 2) * q11EdgeS004G003082F02LogH1) = N3.frac (2028017144833494058001988463290864841493158909061140507545303161733445299549383001430441153474907272282235218631864903187) (206737905657900760038848072477847652094603119068819049900284379866548548517509984604817474179378081638467310204945033935385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (206737905657900760038848072477847652094603119068819049900284379866548548517509984604817474179378081638467310204945033935385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (206737905657900760038848072477847652094603119068819049900284379866548548517509984604817474179378081638467310204945033935385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 206737905657900760038848072477847652094603119068819049900284379866548548517509984604817474179378081638467310204945033935385 + (2028017144833494058001988463290864841493158909061140507545303161733445299549383001430441153474907272282235218631864903187 : Int) * 1) * (206737905657900760038848072477847652094603119068819049900284379866548548517509984604817474179378081638467310204945033935385 : Int) = (208765922802734254096850060941138516936096277977880190407829683028281993817059367606247915332852988910749545423576898838572 : Int) * 1 * 206737905657900760038848072477847652094603119068819049900284379866548548517509984604817474179378081638467310204945033935385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082F02LogY ^ 2) * q11EdgeS004G003082F02LogH1)) = N3.frac (208765922802734254096850060941138516936096277977880190407829683028281993817059367606247915332852988910749545423576898838572) (206737905657900760038848072477847652094603119068819049900284379866548548517509984604817474179378081638467310204945033935385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (206737905657900760038848072477847652094603119068819049900284379866548548517509984604817474179378081638467310204945033935385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (206737905657900760038848072477847652094603119068819049900284379866548548517509984604817474179378081638467310204945033935385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (208765922802734254096850060941138516936096277977880190407829683028281993817059367606247915332852988910749545423576898838572 : Int) * 206737905657900760038848072477847652094603119068819049900284379866548548517509984604817474179378081638467310204945033935385 = (208765922802734254096850060941138516936096277977880190407829683028281993817059367606247915332852988910749545423576898838572 : Int) * 206737905657900760038848072477847652094603119068819049900284379866548548517509984604817474179378081638467310204945033935385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082F02LogY ^ 2) * q11EdgeS004G003082F02LogH1)) = q11EdgeS004G003082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F02LogY ^ 2) 0 5 q11EdgeS004G003082F02LogH1 q11EdgeS004G003082F02LogH0 q11EdgeS004G003082F02LogH1_exact hBridge32
theorem q11EdgeS004G003082F02LogP0_exact : (q11EdgeS004G003082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G003082F02LogP0 := by
  have hBridge1 : q11EdgeS004G003082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G003082F02LogP1_exact : (q11EdgeS004G003082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G003082F02LogP1 := by
  have hBridge1 : q11EdgeS004G003082F02LogP1 = N3.frac (25535115046665147939129) (883063382667866150566201) := rfl
  have hBridge2 : q11EdgeS004G003082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082F02LogY = N3.frac (-159797105877) (939714521899) := rfl
  have hInt4 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-159797105877 : Int) * (-159797105877 : Int) * (883063382667866150566201 : Int) = (25535115046665147939129 : Int) * 939714521899 * 939714521899 := rfl
  have hBridge8 : (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) = N3.frac (25535115046665147939129) (883063382667866150566201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F02LogY ^ 2) = (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) := pow_two q11EdgeS004G003082F02LogY
  have hBridge10 : (q11EdgeS004G003082F02LogY ^ 2) = N3.frac (25535115046665147939129) (883063382667866150566201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (25535115046665147939129 : Int) * (883063382667866150566201 : Int) = (25535115046665147939129 : Int) * 1 * 883063382667866150566201 := rfl
  have hBridge15 : (q11EdgeS004G003082F02LogP0 * (q11EdgeS004G003082F02LogY ^ 2)) = N3.frac (25535115046665147939129) (883063382667866150566201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25535115046665147939129 : Int) * 883063382667866150566201 = (25535115046665147939129 : Int) * 883063382667866150566201 := rfl
  have hBridge19 : (q11EdgeS004G003082F02LogP0 * (q11EdgeS004G003082F02LogY ^ 2)) = q11EdgeS004G003082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F02LogY ^ 2) 0 q11EdgeS004G003082F02LogP0 q11EdgeS004G003082F02LogP1 q11EdgeS004G003082F02LogP0_exact hBridge19
theorem q11EdgeS004G003082F02LogP2_exact : (q11EdgeS004G003082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G003082F02LogP2 := by
  have hBridge1 : q11EdgeS004G003082F02LogP2 = N3.frac (652042100446424840412980061850795555889278641) (779800937808814207730666534975679464312883572401) := rfl
  have hBridge2 : q11EdgeS004G003082F02LogP1 = N3.frac (25535115046665147939129) (883063382667866150566201) := rfl
  have hBridge3 : q11EdgeS004G003082F02LogY = N3.frac (-159797105877) (939714521899) := rfl
  have hInt4 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-159797105877 : Int) * (-159797105877 : Int) * (883063382667866150566201 : Int) = (25535115046665147939129 : Int) * 939714521899 * 939714521899 := rfl
  have hBridge8 : (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) = N3.frac (25535115046665147939129) (883063382667866150566201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F02LogY ^ 2) = (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) := pow_two q11EdgeS004G003082F02LogY
  have hBridge10 : (q11EdgeS004G003082F02LogY ^ 2) = N3.frac (25535115046665147939129) (883063382667866150566201) := hBridge9.trans hBridge8
  have hInt11 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (779800937808814207730666534975679464312883572401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25535115046665147939129 : Int) * (25535115046665147939129 : Int) * (779800937808814207730666534975679464312883572401 : Int) = (652042100446424840412980061850795555889278641 : Int) * 883063382667866150566201 * 883063382667866150566201 := rfl
  have hBridge15 : (q11EdgeS004G003082F02LogP1 * (q11EdgeS004G003082F02LogY ^ 2)) = N3.frac (652042100446424840412980061850795555889278641) (779800937808814207730666534975679464312883572401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (779800937808814207730666534975679464312883572401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (779800937808814207730666534975679464312883572401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (652042100446424840412980061850795555889278641 : Int) * 779800937808814207730666534975679464312883572401 = (652042100446424840412980061850795555889278641 : Int) * 779800937808814207730666534975679464312883572401 := rfl
  have hBridge19 : (q11EdgeS004G003082F02LogP1 * (q11EdgeS004G003082F02LogY ^ 2)) = q11EdgeS004G003082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F02LogY ^ 2) 1 q11EdgeS004G003082F02LogP1 q11EdgeS004G003082F02LogP2 q11EdgeS004G003082F02LogP1_exact hBridge19
theorem q11EdgeS004G003082F02LogP3_exact : (q11EdgeS004G003082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G003082F02LogP3 := by
  have hBridge1 : q11EdgeS004G003082F02LogP3 = N3.frac (16649970050168650718674919924540946607659676553374398112967587843689) (688613653949025794230579187260513704383441783851141555453121117727018601) := rfl
  have hBridge2 : q11EdgeS004G003082F02LogP2 = N3.frac (652042100446424840412980061850795555889278641) (779800937808814207730666534975679464312883572401) := rfl
  have hBridge3 : q11EdgeS004G003082F02LogY = N3.frac (-159797105877) (939714521899) := rfl
  have hInt4 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-159797105877 : Int) * (-159797105877 : Int) * (883063382667866150566201 : Int) = (25535115046665147939129 : Int) * 939714521899 * 939714521899 := rfl
  have hBridge8 : (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) = N3.frac (25535115046665147939129) (883063382667866150566201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F02LogY ^ 2) = (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) := pow_two q11EdgeS004G003082F02LogY
  have hBridge10 : (q11EdgeS004G003082F02LogY ^ 2) = N3.frac (25535115046665147939129) (883063382667866150566201) := hBridge9.trans hBridge8
  have hInt11 : (779800937808814207730666534975679464312883572401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (688613653949025794230579187260513704383441783851141555453121117727018601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (652042100446424840412980061850795555889278641 : Int) * (25535115046665147939129 : Int) * (688613653949025794230579187260513704383441783851141555453121117727018601 : Int) = (16649970050168650718674919924540946607659676553374398112967587843689 : Int) * 779800937808814207730666534975679464312883572401 * 883063382667866150566201 := rfl
  have hBridge15 : (q11EdgeS004G003082F02LogP2 * (q11EdgeS004G003082F02LogY ^ 2)) = N3.frac (16649970050168650718674919924540946607659676553374398112967587843689) (688613653949025794230579187260513704383441783851141555453121117727018601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (688613653949025794230579187260513704383441783851141555453121117727018601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (688613653949025794230579187260513704383441783851141555453121117727018601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16649970050168650718674919924540946607659676553374398112967587843689 : Int) * 688613653949025794230579187260513704383441783851141555453121117727018601 = (16649970050168650718674919924540946607659676553374398112967587843689 : Int) * 688613653949025794230579187260513704383441783851141555453121117727018601 := rfl
  have hBridge19 : (q11EdgeS004G003082F02LogP2 * (q11EdgeS004G003082F02LogY ^ 2)) = q11EdgeS004G003082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F02LogY ^ 2) 2 q11EdgeS004G003082F02LogP2 q11EdgeS004G003082F02LogP3 q11EdgeS004G003082F02LogP2_exact hBridge19
theorem q11EdgeS004G003082F02LogP4_exact : (q11EdgeS004G003082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G003082F02LogP4 := by
  have hBridge1 : q11EdgeS004G003082F02LogP4 = N3.frac (425158900754585581069383911712399958105840776433023672910904362733300857629298011338806881) (608089502607506123748753237844142034635146827622599554384576881879428904795121876006411808904801) := rfl
  have hBridge2 : q11EdgeS004G003082F02LogP3 = N3.frac (16649970050168650718674919924540946607659676553374398112967587843689) (688613653949025794230579187260513704383441783851141555453121117727018601) := rfl
  have hBridge3 : q11EdgeS004G003082F02LogY = N3.frac (-159797105877) (939714521899) := rfl
  have hInt4 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-159797105877 : Int) * (-159797105877 : Int) * (883063382667866150566201 : Int) = (25535115046665147939129 : Int) * 939714521899 * 939714521899 := rfl
  have hBridge8 : (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) = N3.frac (25535115046665147939129) (883063382667866150566201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F02LogY ^ 2) = (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) := pow_two q11EdgeS004G003082F02LogY
  have hBridge10 : (q11EdgeS004G003082F02LogY ^ 2) = N3.frac (25535115046665147939129) (883063382667866150566201) := hBridge9.trans hBridge8
  have hInt11 : (688613653949025794230579187260513704383441783851141555453121117727018601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (608089502607506123748753237844142034635146827622599554384576881879428904795121876006411808904801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16649970050168650718674919924540946607659676553374398112967587843689 : Int) * (25535115046665147939129 : Int) * (608089502607506123748753237844142034635146827622599554384576881879428904795121876006411808904801 : Int) = (425158900754585581069383911712399958105840776433023672910904362733300857629298011338806881 : Int) * 688613653949025794230579187260513704383441783851141555453121117727018601 * 883063382667866150566201 := rfl
  have hBridge15 : (q11EdgeS004G003082F02LogP3 * (q11EdgeS004G003082F02LogY ^ 2)) = N3.frac (425158900754585581069383911712399958105840776433023672910904362733300857629298011338806881) (608089502607506123748753237844142034635146827622599554384576881879428904795121876006411808904801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (608089502607506123748753237844142034635146827622599554384576881879428904795121876006411808904801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (608089502607506123748753237844142034635146827622599554384576881879428904795121876006411808904801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (425158900754585581069383911712399958105840776433023672910904362733300857629298011338806881 : Int) * 608089502607506123748753237844142034635146827622599554384576881879428904795121876006411808904801 = (425158900754585581069383911712399958105840776433023672910904362733300857629298011338806881 : Int) * 608089502607506123748753237844142034635146827622599554384576881879428904795121876006411808904801 := rfl
  have hBridge19 : (q11EdgeS004G003082F02LogP3 * (q11EdgeS004G003082F02LogY ^ 2)) = q11EdgeS004G003082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F02LogY ^ 2) 3 q11EdgeS004G003082F02LogP3 q11EdgeS004G003082F02LogP4 q11EdgeS004G003082F02LogP3_exact hBridge19
theorem q11EdgeS004G003082F02LogP5_exact : (q11EdgeS004G003082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G003082F02LogP5 := by
  have hBridge1 : q11EdgeS004G003082F02LogP5 = N3.frac (10856481443882032591298741536162399459831435788263910932323655538032910636198261674667101999604416997078874346649) (536981573137404571529475512929474421024943166412517012728011376276749476668857102869655777089293718541473532999857231001) := rfl
  have hBridge2 : q11EdgeS004G003082F02LogP4 = N3.frac (425158900754585581069383911712399958105840776433023672910904362733300857629298011338806881) (608089502607506123748753237844142034635146827622599554384576881879428904795121876006411808904801) := rfl
  have hBridge3 : q11EdgeS004G003082F02LogY = N3.frac (-159797105877) (939714521899) := rfl
  have hInt4 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-159797105877 : Int) * (-159797105877 : Int) * (883063382667866150566201 : Int) = (25535115046665147939129 : Int) * 939714521899 * 939714521899 := rfl
  have hBridge8 : (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) = N3.frac (25535115046665147939129) (883063382667866150566201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F02LogY ^ 2) = (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) := pow_two q11EdgeS004G003082F02LogY
  have hBridge10 : (q11EdgeS004G003082F02LogY ^ 2) = N3.frac (25535115046665147939129) (883063382667866150566201) := hBridge9.trans hBridge8
  have hInt11 : (608089502607506123748753237844142034635146827622599554384576881879428904795121876006411808904801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (536981573137404571529475512929474421024943166412517012728011376276749476668857102869655777089293718541473532999857231001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (425158900754585581069383911712399958105840776433023672910904362733300857629298011338806881 : Int) * (25535115046665147939129 : Int) * (536981573137404571529475512929474421024943166412517012728011376276749476668857102869655777089293718541473532999857231001 : Int) = (10856481443882032591298741536162399459831435788263910932323655538032910636198261674667101999604416997078874346649 : Int) * 608089502607506123748753237844142034635146827622599554384576881879428904795121876006411808904801 * 883063382667866150566201 := rfl
  have hBridge15 : (q11EdgeS004G003082F02LogP4 * (q11EdgeS004G003082F02LogY ^ 2)) = N3.frac (10856481443882032591298741536162399459831435788263910932323655538032910636198261674667101999604416997078874346649) (536981573137404571529475512929474421024943166412517012728011376276749476668857102869655777089293718541473532999857231001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (536981573137404571529475512929474421024943166412517012728011376276749476668857102869655777089293718541473532999857231001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (536981573137404571529475512929474421024943166412517012728011376276749476668857102869655777089293718541473532999857231001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10856481443882032591298741536162399459831435788263910932323655538032910636198261674667101999604416997078874346649 : Int) * 536981573137404571529475512929474421024943166412517012728011376276749476668857102869655777089293718541473532999857231001 = (10856481443882032591298741536162399459831435788263910932323655538032910636198261674667101999604416997078874346649 : Int) * 536981573137404571529475512929474421024943166412517012728011376276749476668857102869655777089293718541473532999857231001 := rfl
  have hBridge19 : (q11EdgeS004G003082F02LogP4 * (q11EdgeS004G003082F02LogY ^ 2)) = q11EdgeS004G003082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F02LogY ^ 2) 4 q11EdgeS004G003082F02LogP4 q11EdgeS004G003082F02LogP5 q11EdgeS004G003082F02LogP4_exact hBridge19
theorem q11EdgeS004G003082F02LogP6_exact : (q11EdgeS004G003082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G003082F02LogP6 := by
  have hBridge1 : q11EdgeS004G003082F02LogP6 = N3.frac (277221502671513061329725227924419609016553620248847204599074500232346094101897942116081771331672521672338615316712851665590728697128721) (474188764405028647813340875005448437856822086879615273571615666935512460987697824091416384325404343258376497979555268468311760658350680199997201) := rfl
  have hBridge2 : q11EdgeS004G003082F02LogP5 = N3.frac (10856481443882032591298741536162399459831435788263910932323655538032910636198261674667101999604416997078874346649) (536981573137404571529475512929474421024943166412517012728011376276749476668857102869655777089293718541473532999857231001) := rfl
  have hBridge3 : q11EdgeS004G003082F02LogY = N3.frac (-159797105877) (939714521899) := rfl
  have hInt4 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-159797105877 : Int) * (-159797105877 : Int) * (883063382667866150566201 : Int) = (25535115046665147939129 : Int) * 939714521899 * 939714521899 := rfl
  have hBridge8 : (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) = N3.frac (25535115046665147939129) (883063382667866150566201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F02LogY ^ 2) = (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) := pow_two q11EdgeS004G003082F02LogY
  have hBridge10 : (q11EdgeS004G003082F02LogY ^ 2) = N3.frac (25535115046665147939129) (883063382667866150566201) := hBridge9.trans hBridge8
  have hInt11 : (536981573137404571529475512929474421024943166412517012728011376276749476668857102869655777089293718541473532999857231001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (474188764405028647813340875005448437856822086879615273571615666935512460987697824091416384325404343258376497979555268468311760658350680199997201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10856481443882032591298741536162399459831435788263910932323655538032910636198261674667101999604416997078874346649 : Int) * (25535115046665147939129 : Int) * (474188764405028647813340875005448437856822086879615273571615666935512460987697824091416384325404343258376497979555268468311760658350680199997201 : Int) = (277221502671513061329725227924419609016553620248847204599074500232346094101897942116081771331672521672338615316712851665590728697128721 : Int) * 536981573137404571529475512929474421024943166412517012728011376276749476668857102869655777089293718541473532999857231001 * 883063382667866150566201 := rfl
  have hBridge15 : (q11EdgeS004G003082F02LogP5 * (q11EdgeS004G003082F02LogY ^ 2)) = N3.frac (277221502671513061329725227924419609016553620248847204599074500232346094101897942116081771331672521672338615316712851665590728697128721) (474188764405028647813340875005448437856822086879615273571615666935512460987697824091416384325404343258376497979555268468311760658350680199997201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (474188764405028647813340875005448437856822086879615273571615666935512460987697824091416384325404343258376497979555268468311760658350680199997201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (474188764405028647813340875005448437856822086879615273571615666935512460987697824091416384325404343258376497979555268468311760658350680199997201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (277221502671513061329725227924419609016553620248847204599074500232346094101897942116081771331672521672338615316712851665590728697128721 : Int) * 474188764405028647813340875005448437856822086879615273571615666935512460987697824091416384325404343258376497979555268468311760658350680199997201 = (277221502671513061329725227924419609016553620248847204599074500232346094101897942116081771331672521672338615316712851665590728697128721 : Int) * 474188764405028647813340875005448437856822086879615273571615666935512460987697824091416384325404343258376497979555268468311760658350680199997201 := rfl
  have hBridge19 : (q11EdgeS004G003082F02LogP5 * (q11EdgeS004G003082F02LogY ^ 2)) = q11EdgeS004G003082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F02LogY ^ 2) 5 q11EdgeS004G003082F02LogP5 q11EdgeS004G003082F02LogP6 q11EdgeS004G003082F02LogP5_exact hBridge19
def q11EdgeS004G003082F02LogPositive : QI := ⟨((1716503981967 : Rat) / 549755813888), ((3433007964387 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G003082F02LogPositive_exact : logPos q11EdgeS004G003082F02LogArgument q11EdgeS004G003082F02LogK = q11EdgeS004G003082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G003082F02LogArgument q11EdgeS004G003082F02LogK q11EdgeS004G003082F02LogDown q11EdgeS004G003082F02LogUp q11EdgeS004G003082F02LogY q11EdgeS004G003082F02LogH0 q11EdgeS004G003082F02LogP6 q11EdgeS004G003082F02LogPositive
    q11EdgeS004G003082F02LogDown_exact q11EdgeS004G003082F02LogUp_exact q11EdgeS004G003082F02LogY_exact q11EdgeS004G003082F02LogH0_exact q11EdgeS004G003082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F02LogDown = N3.frac (389958708011) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G003082F02LogUp = N3.frac (779917416023) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G003082F02LogY = N3.frac (-159797105877) (939714521899) := rfl
  have hBridge7 : q11EdgeS004G003082F02LogH0 = N3.frac (208765922802734254096850060941138516936096277977880190407829683028281993817059367606247915332852988910749545423576898838572) (206737905657900760038848072477847652094603119068819049900284379866548548517509984604817474179378081638467310204945033935385) := rfl
  have hBridge8 : q11EdgeS004G003082F02LogP6 = N3.frac (277221502671513061329725227924419609016553620248847204599074500232346094101897942116081771331672521672338615316712851665590728697128721) (474188764405028647813340875005448437856822086879615273571615666935512460987697824091416384325404343258376497979555268468311760658350680199997201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (389958708011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389958708010 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G003082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (939714521899 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 939714521898 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-159797105877 : Int) * 1 < (0 : Int) * 939714521899 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159797105876 rfl
  have hBridge16 : q11EdgeS004G003082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G003082F02LogY) = N3.frac (159797105877) (939714521899) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-159797105877) (939714521899))
  have hInt18 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (206737905657900760038848072477847652094603119068819049900284379866548548517509984604817474179378081638467310204945033935385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (194274612173714779771894841095218306656639655953909463555589159650431370693404300412874903200635051352052098976380446270164645733496115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-159797105877 : Int) * (208765922802734254096850060941138516936096277977880190407829683028281993817059367606247915332852988910749545423576898838572 : Int) * (194274612173714779771894841095218306656639655953909463555589159650431370693404300412874903200635051352052098976380446270164645733496115 : Int) = (-33360190269618134187008970200405013855760134575096944250620879668653727751397295134170262173154440765446952013480938515758608215487644 : Int) * 939714521899 * 206737905657900760038848072477847652094603119068819049900284379866548548517509984604817474179378081638467310204945033935385 := rfl
  have hBridge22 : (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogH0) = N3.frac (-33360190269618134187008970200405013855760134575096944250620879668653727751397295134170262173154440765446952013480938515758608215487644) (194274612173714779771894841095218306656639655953909463555589159650431370693404300412874903200635051352052098976380446270164645733496115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (194274612173714779771894841095218306656639655953909463555589159650431370693404300412874903200635051352052098976380446270164645733496115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (194274612173714779771894841095218306656639655953909463555589159650431370693404300412874903200635051352052098976380446270164645733496115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-33360190269618134187008970200405013855760134575096944250620879668653727751397295134170262173154440765446952013480938515758608215487644 : Int) * (194274612173714779771894841095218306656639655953909463555589159650431370693404300412874903200635051352052098976380446270164645733496115 : Int) = (-66720380539236268374017940400810027711520269150193888501241759337307455502794590268340524346308881530893904026961877031517216430975288 : Int) * 1 * 194274612173714779771894841095218306656639655953909463555589159650431370693404300412874903200635051352052098976380446270164645733496115 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogH0)) = N3.frac (-66720380539236268374017940400810027711520269150193888501241759337307455502794590268340524346308881530893904026961877031517216430975288) (194274612173714779771894841095218306656639655953909463555589159650431370693404300412874903200635051352052098976380446270164645733496115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (474188764405028647813340875005448437856822086879615273571615666935512460987697824091416384325404343258376497979555268468311760658350680199997201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (445602068032749044971312072149659297800719979587581107573408906591283114741611350086747951666082580064903354625795718585346176198740926926021815438853204699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (159797105877 : Int) * (277221502671513061329725227924419609016553620248847204599074500232346094101897942116081771331672521672338615316712851665590728697128721 : Int) * (445602068032749044971312072149659297800719979587581107573408906591283114741611350086747951666082580064903354625795718585346176198740926926021815438853204699 : Int) = (44299193813780811013094496653956437215793162700552687840513789249839069899308390682971936237876977229166270813960337445212997471364660495534593317 : Int) * 939714521899 * 474188764405028647813340875005448437856822086879615273571615666935512460987697824091416384325404343258376497979555268468311760658350680199997201 := rfl
  have hBridge32 : ((-q11EdgeS004G003082F02LogY) * q11EdgeS004G003082F02LogP6) = N3.frac (44299193813780811013094496653956437215793162700552687840513789249839069899308390682971936237876977229166270813960337445212997471364660495534593317) (445602068032749044971312072149659297800719979587581107573408906591283114741611350086747951666082580064903354625795718585346176198740926926021815438853204699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (939714521899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-159797105877 : Int) * (-159797105877 : Int) * (883063382667866150566201 : Int) = (25535115046665147939129 : Int) * 939714521899 * 939714521899 := rfl
  have hBridge37 : (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) = N3.frac (25535115046665147939129) (883063382667866150566201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G003082F02LogY ^ 2) = (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogY) := pow_two q11EdgeS004G003082F02LogY
  have hBridge39 : (q11EdgeS004G003082F02LogY ^ 2) = N3.frac (25535115046665147939129) (883063382667866150566201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 883063382667866150566201 - (25535115046665147939129 : Int) * 1) * (883063382667866150566201 : Int) = (857528267621201002627072 : Int) * 1 * 883063382667866150566201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G003082F02LogY ^ 2)) = N3.frac (857528267621201002627072) (883063382667866150566201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (445602068032749044971312072149659297800719979587581107573408906591283114741611350086747951666082580064903354625795718585346176198740926926021815438853204699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (883063382667866150566201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (432716809402873563421757992862672772992324154578547460729922590013935384205366028027770095897336763435768923545383998920793828119647135546312211248057417728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (857528267621201002627072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (44299193813780811013094496653956437215793162700552687840513789249839069899308390682971936237876977229166270813960337445212997471364660495534593317 : Int) * 883063382667866150566201 * (432716809402873563421757992862672772992324154578547460729922590013935384205366028027770095897336763435768923545383998920793828119647135546312211248057417728 : Int) = (44299193813780811013094496653956437215793162700552687840513789249839069899308390682971936237876977229166270813960337445212997471364660495534593317 : Int) * 445602068032749044971312072149659297800719979587581107573408906591283114741611350086747951666082580064903354625795718585346176198740926926021815438853204699 * (857528267621201002627072 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G003082F02LogY) * q11EdgeS004G003082F02LogP6) / ((1 : Rat) - (q11EdgeS004G003082F02LogY ^ 2))) = N3.frac (44299193813780811013094496653956437215793162700552687840513789249839069899308390682971936237876977229166270813960337445212997471364660495534593317) (432716809402873563421757992862672772992324154578547460729922590013935384205366028027770095897336763435768923545383998920793828119647135546312211248057417728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (432716809402873563421757992862672772992324154578547460729922590013935384205366028027770095897336763435768923545383998920793828119647135546312211248057417728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (216358404701436781710878996431336386496162077289273730364961295006967692102683014013885047948668381717884461772691999460396914059823567773156105624028708864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (44299193813780811013094496653956437215793162700552687840513789249839069899308390682971936237876977229166270813960337445212997471364660495534593317 : Int) * (216358404701436781710878996431336386496162077289273730364961295006967692102683014013885047948668381717884461772691999460396914059823567773156105624028708864 : Int) = (44299193813780811013094496653956437215793162700552687840513789249839069899308390682971936237876977229166270813960337445212997471364660495534593317 : Int) * 1 * 432716809402873563421757992862672772992324154578547460729922590013935384205366028027770095897336763435768923545383998920793828119647135546312211248057417728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G003082F02LogY) * q11EdgeS004G003082F02LogP6) / ((1 : Rat) - (q11EdgeS004G003082F02LogY ^ 2)))) = N3.frac (44299193813780811013094496653956437215793162700552687840513789249839069899308390682971936237876977229166270813960337445212997471364660495534593317) (216358404701436781710878996431336386496162077289273730364961295006967692102683014013885047948668381717884461772691999460396914059823567773156105624028708864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G003082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G003082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G003082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G003082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((779917416023 : Int) * 549755813888 - (389958708011 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G003082F02LogUp - q11EdgeS004G003082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (779917416022 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (389958708011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (779917416022 : Int) = (1 : Int) * 1099511627776 * (389958708011 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G003082F02LogUp - q11EdgeS004G003082F02LogDown) / q11EdgeS004G003082F02LogDown) = N3.frac (1) (779917416022) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (194274612173714779771894841095218306656639655953909463555589159650431370693404300412874903200635051352052098976380446270164645733496115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (216358404701436781710878996431336386496162077289273730364961295006967692102683014013885047948668381717884461772691999460396914059823567773156105624028708864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (83297985810053160958688413626064508801022399756370386190510098577682561459532960395345743460237326961385517782486419792252811913032073592665100665251052912640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-66720380539236268374017940400810027711520269150193888501241759337307455502794590268340524346308881530893904026961877031517216430975288 : Int) * 216358404701436781710878996431336386496162077289273730364961295006967692102683014013885047948668381717884461772691999460396914059823567773156105624028708864 - (44299193813780811013094496653956437215793162700552687840513789249839069899308390682971936237876977229166270813960337445212997471364660495534593317 : Int) * 194274612173714779771894841095218306656639655953909463555589159650431370693404300412874903200635051352052098976380446270164645733496115) * (83297985810053160958688413626064508801022399756370386190510098577682561459532960395345743460237326961385517782486419792252811913032073592665100665251052912640 : Int) = (-28607306186474474622781544716539745754010028872480483518207606558772994840348031161911524823185472919471165219471079154617389016653245236248480633102374325413 : Int) * 194274612173714779771894841095218306656639655953909463555589159650431370693404300412874903200635051352052098976380446270164645733496115 * 216358404701436781710878996431336386496162077289273730364961295006967692102683014013885047948668381717884461772691999460396914059823567773156105624028708864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082F02LogY) * q11EdgeS004G003082F02LogP6) / ((1 : Rat) - (q11EdgeS004G003082F02LogY ^ 2))))) = N3.frac (-28607306186474474622781544716539745754010028872480483518207606558772994840348031161911524823185472919471165219471079154617389016653245236248480633102374325413) (83297985810053160958688413626064508801022399756370386190510098577682561459532960395345743460237326961385517782486419792252811913032073592665100665251052912640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G003082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (83297985810053160958688413626064508801022399756370386190510098577682561459532960395345743460237326961385517782486419792252811913032073592665100665251052912640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1588782993508399218724983475228586364765594477775008891878320666841174344244631965548434132771250285365782123231628795476013410816804382184316647820492800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-28607306186474474622781544716539745754010028872480483518207606558772994840348031161911524823185472919471165219471079154617389016653245236248480633102374325413 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 83297985810053160958688413626064508801022399756370386190510098577682561459532960395345743460237326961385517782486419792252811913032073592665100665251052912640) * (1588782993508399218724983475228586364765594477775008891878320666841174344244631965548434132771250285365782123231628795476013410816804382184316647820492800000000000000000000 : Int) = (4960661198927477424837851911783592962746755795484097560629861601942924547188375746723803031226323099008999040748797378741250863593243755263293764725150210095029422602962863 : Int) * 83297985810053160958688413626064508801022399756370386190510098577682561459532960395345743460237326961385517782486419792252811913032073592665100665251052912640 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082F02LogY) * q11EdgeS004G003082F02LogP6) / ((1 : Rat) - (q11EdgeS004G003082F02LogY ^ 2))))) + ((q11EdgeS004G003082F02LogK : Rat) * L2.lo)) = N3.frac (4960661198927477424837851911783592962746755795484097560629861601942924547188375746723803031226323099008999040748797378741250863593243755263293764725150210095029422602962863) (1588782993508399218724983475228586364765594477775008891878320666841174344244631965548434132771250285365782123231628795476013410816804382184316647820492800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (194274612173714779771894841095218306656639655953909463555589159650431370693404300412874903200635051352052098976380446270164645733496115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (216358404701436781710878996431336386496162077289273730364961295006967692102683014013885047948668381717884461772691999460396914059823567773156105624028708864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (83297985810053160958688413626064508801022399756370386190510098577682561459532960395345743460237326961385517782486419792252811913032073592665100665251052912640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-66720380539236268374017940400810027711520269150193888501241759337307455502794590268340524346308881530893904026961877031517216430975288 : Int) * 216358404701436781710878996431336386496162077289273730364961295006967692102683014013885047948668381717884461772691999460396914059823567773156105624028708864 + (44299193813780811013094496653956437215793162700552687840513789249839069899308390682971936237876977229166270813960337445212997471364660495534593317 : Int) * 194274612173714779771894841095218306656639655953909463555589159650431370693404300412874903200635051352052098976380446270164645733496115) * (83297985810053160958688413626064508801022399756370386190510098577682561459532960395345743460237326961385517782486419792252811913032073592665100665251052912640 : Int) = (-28607306152364095386170320236456983330463572216319748238782036921577377117971947339444063997297082016305892753013050627867929183839237183297692051540737471323 : Int) * 194274612173714779771894841095218306656639655953909463555589159650431370693404300412874903200635051352052098976380446270164645733496115 * 216358404701436781710878996431336386496162077289273730364961295006967692102683014013885047948668381717884461772691999460396914059823567773156105624028708864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082F02LogY) * q11EdgeS004G003082F02LogP6) / ((1 : Rat) - (q11EdgeS004G003082F02LogY ^ 2))))) = N3.frac (-28607306152364095386170320236456983330463572216319748238782036921577377117971947339444063997297082016305892753013050627867929183839237183297692051540737471323) (83297985810053160958688413626064508801022399756370386190510098577682561459532960395345743460237326961385517782486419792252811913032073592665100665251052912640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (83297985810053160958688413626064508801022399756370386190510098577682561459532960395345743460237326961385517782486419792252811913032073592665100665251052912640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (779917416022 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (83297985810053160958688413626064508801022399756370386190510098577682561459532960395345743460237326961385517782486419792252811913032073592665100665251052912640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-28607306152364095386170320236456983330463572216319748238782036921577377117971947339444063997297082016305892753013050627867929183839237183297692051540737471323 : Int) * 779917416022 + (1 : Int) * 83297985810053160958688413626064508801022399756370386190510098577682561459532960395345743460237326961385517782486419792252811913032073592665100665251052912640) * (83297985810053160958688413626064508801022399756370386190510098577682561459532960395345743460237326961385517782486419792252811913032073592665100665251052912640 : Int) = (-28607306152257291788636984114863110603109322046838690136563959119424908725176974471678224085210162719462898414198542551376190419911654164550710708095226426203 : Int) * 83297985810053160958688413626064508801022399756370386190510098577682561459532960395345743460237326961385517782486419792252811913032073592665100665251052912640 * 779917416022 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082F02LogY) * q11EdgeS004G003082F02LogP6) / ((1 : Rat) - (q11EdgeS004G003082F02LogY ^ 2))))) + ((q11EdgeS004G003082F02LogUp - q11EdgeS004G003082F02LogDown) / q11EdgeS004G003082F02LogDown)) = N3.frac (-28607306152257291788636984114863110603109322046838690136563959119424908725176974471678224085210162719462898414198542551376190419911654164550710708095226426203) (83297985810053160958688413626064508801022399756370386190510098577682561459532960395345743460237326961385517782486419792252811913032073592665100665251052912640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G003082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (83297985810053160958688413626064508801022399756370386190510098577682561459532960395345743460237326961385517782486419792252811913032073592665100665251052912640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1588782993508399218724983475228586364765594477775008891878320666841174344244631965548434132771250285365782123231628795476013410816804382184316647820492800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-28607306152257291788636984114863110603109322046838690136563959119424908725176974471678224085210162719462898414198542551376190419911654164550710708095226426203 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 83297985810053160958688413626064508801022399756370386190510098577682561459532960395345743460237326961385517782486419792252811913032073592665100665251052912640) * (1588782993508399218724983475228586364765594477775008891878320666841174344244631965548434132771250285365782123231628795476013410816804382184316647820492800000000000000000000 : Int) = (4960661199580118393819805542817049783343339140778518106697075794106962977328367643984883077789909810930404747584996628734539403206090571720260813075909874004432756330346577 : Int) * 83297985810053160958688413626064508801022399756370386190510098577682561459532960395345743460237326961385517782486419792252811913032073592665100665251052912640 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082F02LogY) * q11EdgeS004G003082F02LogP6) / ((1 : Rat) - (q11EdgeS004G003082F02LogY ^ 2))))) + ((q11EdgeS004G003082F02LogUp - q11EdgeS004G003082F02LogDown) / q11EdgeS004G003082F02LogDown)) + ((q11EdgeS004G003082F02LogK : Rat) * L2.hi)) = N3.frac (4960661199580118393819805542817049783343339140778518106697075794106962977328367643984883077789909810930404747584996628734539403206090571720260813075909874004432756330346577) (1588782993508399218724983475228586364765594477775008891878320666841174344244631965548434132771250285365782123231628795476013410816804382184316647820492800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1588782993508399218724983475228586364765594477775008891878320666841174344244631965548434132771250285365782123231628795476013410816804382184316647820492800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3433007963934 : Int) * 1588782993508399218724983475228586364765594477775008891878320666841174344244631965548434132771250285365782123231628795476013410816804382184316647820492800000000000000000000 ≤ (4960661198927477424837851911783592962746755795484097560629861601942924547188375746723803031226323099008999040748797378741250863593243755263293764725150210095029422602962863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 759307554267400592127052582495857434384568354590800438290850232257146129205874141918500915593184457263308386601005144296873750541416074850950699187512892797104457607282688 rfl
  have hInt115 : (4960661198927477424837851911783592962746755795484097560629861601942924547188375746723803031226323099008999040748797378741250863593243755263293764725150210095029422602962863 : Int) * 1099511627776 < ((3433007963934 : Int)+1) * 1588782993508399218724983475228586364765594477775008891878320666841174344244631965548434132771250285365782123231628795476013410816804382184316647820492800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 829475439240998626597930892732728930381026123184208453587470434584028215038757823629933217178065828102473736630623651179139660275388307333365948632979907202895542392717311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082F02LogY) * q11EdgeS004G003082F02LogP6) / ((1 : Rat) - (q11EdgeS004G003082F02LogY ^ 2))))) + ((q11EdgeS004G003082F02LogK : Rat) * L2.lo))) = N3.frac (3433007963934) 1099511627776 := root129_rdn_cert (3433007963934 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1588782993508399218724983475228586364765594477775008891878320666841174344244631965548434132771250285365782123231628795476013410816804382184316647820492800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3433007964387 : Int)-1) * 1588782993508399218724983475228586364765594477775008891878320666841174344244631965548434132771250285365782123231628795476013410816804382184316647820492800000000000000000000 < (4960661199580118393819805542817049783343339140778518106697075794106962977328367643984883077789909810930404747584996628734539403206090571720260813075909874004432756330346577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215728647124716154584339709533777969055668977348252841220667153088493043612903762989373616616428773495077047095828854105872065285179715677680155515506552313733263499722751 rfl
  have hInt119 : (4960661199580118393819805542817049783343339140778518106697075794106962977328367643984883077789909810930404747584996628734539403206090571720260813075909874004432756330346577 : Int) * 1099511627776 ≤ (3433007964387 : Int) * 1588782993508399218724983475228586364765594477775008891878320666841174344244631965548434132771250285365782123231628795476013410816804382184316647820492800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1373054346383683064140643765694808395709925500426756050657653513752681300631728202559060516154821511870705076135799941370141345531624666506636492304986247686266736500277248 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082F02LogY) * q11EdgeS004G003082F02LogP6) / ((1 : Rat) - (q11EdgeS004G003082F02LogY ^ 2))))) + ((q11EdgeS004G003082F02LogUp - q11EdgeS004G003082F02LogDown) / q11EdgeS004G003082F02LogDown)) + ((q11EdgeS004G003082F02LogK : Rat) * L2.hi))) = N3.frac (3433007964387) 1099511627776 := root129_rup_cert (3433007964387 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G003082F02LogPositive.lo = N3.frac (1716503981967) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G003082F02LogPositive.hi = N3.frac (3433007964387) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3433007963934 : Int) * 549755813888 = (1716503981967 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082F02LogY) * q11EdgeS004G003082F02LogP6) / ((1 : Rat) - (q11EdgeS004G003082F02LogY ^ 2))))) + ((q11EdgeS004G003082F02LogK : Rat) * L2.lo))) = q11EdgeS004G003082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3433007964387 : Int) * 1099511627776 = (3433007964387 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G003082F02LogY * q11EdgeS004G003082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082F02LogY) * q11EdgeS004G003082F02LogP6) / ((1 : Rat) - (q11EdgeS004G003082F02LogY ^ 2))))) + ((q11EdgeS004G003082F02LogUp - q11EdgeS004G003082F02LogDown) / q11EdgeS004G003082F02LogDown)) + ((q11EdgeS004G003082F02LogK : Rat) * L2.hi))) = q11EdgeS004G003082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G003082F02LogValue : QI := ⟨((1716503981967 : Rat) / 549755813888), ((3433007964387 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G003082F02LogValue_exact : logI q11EdgeS004G003082F02LogArgument = q11EdgeS004G003082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G003082F02LogArgument q11EdgeS004G003082F02LogK q11EdgeS004G003082F02LogPositive q11EdgeS004G003082F02LogValue q11EdgeS004G003082F02LogK_exact q11EdgeS004G003082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F02LogArgument = N3.frac (1048788974202119342567074888969064715220681) (46205039170185988452510448291542025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46205039170185988452510448291542025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46205039170185988452510448291542024999999 rfl
  have hInt7 : (0 : Int) * 46205039170185988452510448291542025000000 < (1048788974202119342567074888969064715220681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048788974202119342567074888969064715220680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G003082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082F02LogPositive.lo = N3.frac (1716503981967) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G003082F02LogPositive.hi = N3.frac (3433007964387) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G003082F02LogValue.lo = N3.frac (1716503981967) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G003082F02LogValue.hi = N3.frac (3433007964387) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1716503981967 : Int) * 549755813888 = (1716503981967 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G003082F02LogPositive.lo = q11EdgeS004G003082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3433007964387 : Int) * 1099511627776 = (3433007964387 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G003082F02LogPositive.hi = q11EdgeS004G003082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G003082F02AtanMagnitude : Rat := ((1016417909250012351709 : Rat) / 125234212410000000000)
def q11EdgeS004G003082F02AtanReduced : Rat := ((125234212410000000000 : Rat) / 1016417909250012351709)
def q11EdgeS004G003082F02AtanRatio : Rat := ((125234212410000000000 : Rat) / 1016417909250012351709)
def q11EdgeS004G003082F02AtanDown : Rat := ((135472300799 : Rat) / 1099511627776)
def q11EdgeS004G003082F02AtanUp : Rat := ((529188675 : Rat) / 4294967296)
def q11EdgeS004G003082F02AtanIndex : Nat := 0
theorem q11EdgeS004G003082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G003082F02AtanArgument = q11EdgeS004G003082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G003082F02AtanArgument = N3.frac (1016417909250012351709) (125234212410000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt5 : (0 : Int) * 125234212410000000000 ≤ (1016417909250012351709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016417909250012351709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G003082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G003082F02AtanMagnitude = N3.frac (1016417909250012351709) (125234212410000000000) := rfl
  have hInt8 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1016417909250012351709 : Int) * 125234212410000000000 = (1016417909250012351709 : Int) * 125234212410000000000 := rfl
  have hBridge11 : q11EdgeS004G003082F02AtanArgument = q11EdgeS004G003082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G003082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G003082F02AtanMagnitude = q11EdgeS004G003082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G003082F02AtanMagnitude = N3.frac (1016417909250012351709) (125234212410000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt5 : (1 : Int) * 125234212410000000000 < (1016417909250012351709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 891183696840012351708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G003082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1016417909250012351709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1016417909250012351709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 125234212410000000000 * (1016417909250012351709 : Int) = (125234212410000000000 : Int) * 1 * (1016417909250012351709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G003082F02AtanMagnitude) = N3.frac (125234212410000000000) (1016417909250012351709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G003082F02AtanReduced = N3.frac (125234212410000000000) (1016417909250012351709) := rfl
  have hInt14 : (1016417909250012351709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1016417909250012351709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (125234212410000000000 : Int) * 1016417909250012351709 = (125234212410000000000 : Int) * 1016417909250012351709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G003082F02AtanMagnitude) = q11EdgeS004G003082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G003082F02AtanIndex_exact : atIdx q11EdgeS004G003082F02AtanReduced = q11EdgeS004G003082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G003082F02AtanReduced = N3.frac (125234212410000000000) (1016417909250012351709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1016417909250012351709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016417909250012351708 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (125234212410000000000 : Int) * 8 < (1 : Int) * 1016417909250012351709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14544209970012351708 rfl
  have hBridge13 : q11EdgeS004G003082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G003082F02AtanIndex]
theorem q11EdgeS004G003082F02AtanRatio_exact : (q11EdgeS004G003082F02AtanReduced - (q11EdgeS004G003082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G003082F02AtanReduced * ((q11EdgeS004G003082F02AtanIndex : Rat) / 4)) = q11EdgeS004G003082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G003082F02AtanReduced = N3.frac (125234212410000000000) (1016417909250012351709) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G003082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G003082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G003082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G003082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1016417909250012351709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1016417909250012351709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((125234212410000000000 : Int) * 1 - (0 : Int) * 1016417909250012351709) * (1016417909250012351709 : Int) = (125234212410000000000 : Int) * 1016417909250012351709 * 1 := rfl
  have hBridge16 : (q11EdgeS004G003082F02AtanReduced - ((q11EdgeS004G003082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (125234212410000000000) (1016417909250012351709) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1016417909250012351709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125234212410000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1016417909250012351709 * 1 := rfl
  have hBridge22 : (q11EdgeS004G003082F02AtanReduced * ((q11EdgeS004G003082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G003082F02AtanReduced * ((q11EdgeS004G003082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1016417909250012351709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1016417909250012351709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (125234212410000000000 : Int) * 1 * (1016417909250012351709 : Int) = (125234212410000000000 : Int) * 1016417909250012351709 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G003082F02AtanReduced - ((q11EdgeS004G003082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082F02AtanReduced * ((q11EdgeS004G003082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (125234212410000000000) (1016417909250012351709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G003082F02AtanRatio = N3.frac (125234212410000000000) (1016417909250012351709) := rfl
  have hInt35 : (1016417909250012351709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1016417909250012351709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (125234212410000000000 : Int) * 1016417909250012351709 = (125234212410000000000 : Int) * 1016417909250012351709 := rfl
  have hBridge38 : ((q11EdgeS004G003082F02AtanReduced - ((q11EdgeS004G003082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082F02AtanReduced * ((q11EdgeS004G003082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G003082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G003082F02AtanDown_exact : rdn q11EdgeS004G003082F02AtanRatio = q11EdgeS004G003082F02AtanDown := by
  have hBridge1 : q11EdgeS004G003082F02AtanRatio = N3.frac (125234212410000000000) (1016417909250012351709) := rfl
  have hInt2 : 0 < (1016417909250012351709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (135472300799 : Int) * 1016417909250012351709 ≤ (125234212410000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 756082094972970284509 rfl
  have hInt4 : (125234212410000000000 : Int) * 1099511627776 < ((135472300799 : Int)+1) * 1016417909250012351709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260335814277042067199 rfl
  have hBridge5 : (rdn q11EdgeS004G003082F02AtanRatio) = N3.frac (135472300799) 1099511627776 := root129_rdn_cert (135472300799 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082F02AtanDown = N3.frac (135472300799) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (135472300799 : Int) * 1099511627776 = (135472300799 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G003082F02AtanRatio) = q11EdgeS004G003082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G003082F02AtanUp_exact : rup q11EdgeS004G003082F02AtanRatio = q11EdgeS004G003082F02AtanUp := by
  have hBridge1 : q11EdgeS004G003082F02AtanRatio = N3.frac (125234212410000000000) (1016417909250012351709) := rfl
  have hInt2 : 0 < (1016417909250012351709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((135472300800 : Int)-1) * 1016417909250012351709 < (125234212410000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 756082094972970284508 rfl
  have hInt4 : (125234212410000000000 : Int) * 1099511627776 ≤ (135472300800 : Int) * 1016417909250012351709 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 260335814277042067200 rfl
  have hBridge5 : (rup q11EdgeS004G003082F02AtanRatio) = N3.frac (135472300800) 1099511627776 := root129_rup_cert (135472300800 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082F02AtanUp = N3.frac (529188675) (4294967296) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (135472300800 : Int) * 4294967296 = (529188675 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G003082F02AtanRatio) = q11EdgeS004G003082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G003082F02AtanH0 : Rat := ((809329673534276229544712349318891035180069835343907876229362205314558268202374350106761576601164628706695746589297434995823 : Rat) / (315 * 2 ^ 400))
def q11EdgeS004G003082F02AtanH1 : Rat := ((222257663487752371424867305510220322503656274946658725806947091048417243491517370294784208832444817 : Rat) / (315 * 2 ^ 320))
def q11EdgeS004G003082F02AtanH2 : Rat := ((110118424399880497955470271003656053706668297044126016569297092328015716463 : Rat) / (315 * 2 ^ 240))
def q11EdgeS004G003082F02AtanH3 : Rat := ((13000134069457588883239651339900714774585219481885 : Rat) / (63 * 2 ^ 160))
def q11EdgeS004G003082F02AtanH4 : Rat := ((1193909937927904390674757 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G003082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082F02AtanP1 : Rat := ((18352744283774736038401 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G003082F02AtanP2 : Rat := ((336823222745626248888796258352163275746636801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G003082F02AtanP3 : Rat := ((6181630475887376791779994707438359601231027790610427043606135795201 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G003082F02AtanP4 : Rat := ((113449883380749755672955053911417233907196446770699404597990158412383063708833062607513601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G003082F02AtanP5 : Rat := ((2082116698710965503887930197803933302262236108409526255302863119455383968223506844810874834672686177375465792001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G003082F02AtanP6 : Rat := ((38212555340419596463537327128269101872532800302139379698604911081078880887983451916525957900939995691578086483189400643509948614630401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G003082F02AtanH6_exact : hsum (-q11EdgeS004G003082F02AtanDown ^ 2) 6 0 = q11EdgeS004G003082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G003082F02AtanDown = N3.frac (135472300799) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135472300799 : Int) * (135472300799 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18352744283774736038401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanDown) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F02AtanDown ^ 2) = (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanDown) := pow_two q11EdgeS004G003082F02AtanDown
  have hBridge8 : (q11EdgeS004G003082F02AtanDown ^ 2) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F02AtanDown ^ 2)) = N3.frac (-18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G003082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G003082F02AtanH5_exact : hsum (-q11EdgeS004G003082F02AtanDown ^ 2) 5 1 = q11EdgeS004G003082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G003082F02AtanDown = N3.frac (135472300799) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135472300799 : Int) * (135472300799 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18352744283774736038401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanDown) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F02AtanDown ^ 2) = (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanDown) := pow_two q11EdgeS004G003082F02AtanDown
  have hBridge8 : (q11EdgeS004G003082F02AtanDown ^ 2) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F02AtanDown ^ 2)) = N3.frac (-18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-18352744283774736038401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F02AtanDown ^ 2)) * q11EdgeS004G003082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082F02AtanDown ^ 2)) * q11EdgeS004G003082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082F02AtanDown ^ 2)) * q11EdgeS004G003082F02AtanH6)) = q11EdgeS004G003082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F02AtanDown ^ 2) 5 0 q11EdgeS004G003082F02AtanH6 q11EdgeS004G003082F02AtanH5 q11EdgeS004G003082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7f9b327ff8bcb9b2 : q11EdgeS004G003082F02AtanH4 = N3.frac (1193909937927904390674757) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G003082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F02AtanH4_exact : hsum (-q11EdgeS004G003082F02AtanDown ^ 2) 4 2 = q11EdgeS004G003082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G003082F02AtanDown = N3.frac (135472300799) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135472300799 : Int) * (135472300799 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18352744283774736038401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanDown) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F02AtanDown ^ 2) = (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanDown) := pow_two q11EdgeS004G003082F02AtanDown
  have hBridge8 : (q11EdgeS004G003082F02AtanDown ^ 2) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F02AtanDown ^ 2)) = N3.frac (-18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F02AtanH4 = N3.frac (1193909937927904390674757) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7f9b327ff8bcb9b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-18352744283774736038401 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1668431298524976003491 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F02AtanDown ^ 2)) * q11EdgeS004G003082F02AtanH5) = N3.frac (-1668431298524976003491) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1668431298524976003491 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1193909937927904390674757 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082F02AtanDown ^ 2)) * q11EdgeS004G003082F02AtanH5)) = N3.frac (1193909937927904390674757) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1193909937927904390674757 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1193909937927904390674757 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082F02AtanDown ^ 2)) * q11EdgeS004G003082F02AtanH5)) = q11EdgeS004G003082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F02AtanDown ^ 2) 4 1 q11EdgeS004G003082F02AtanH5 q11EdgeS004G003082F02AtanH4 q11EdgeS004G003082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_37f74da9afe7a6d0 : q11EdgeS004G003082F02AtanH3 = N3.frac (13000134069457588883239651339900714774585219481885) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G003082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F02AtanH3_exact : hsum (-q11EdgeS004G003082F02AtanDown ^ 2) 3 3 = q11EdgeS004G003082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G003082F02AtanDown = N3.frac (135472300799) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135472300799 : Int) * (135472300799 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18352744283774736038401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanDown) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F02AtanDown ^ 2) = (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanDown) := pow_two q11EdgeS004G003082F02AtanDown
  have hBridge8 : (q11EdgeS004G003082F02AtanDown ^ 2) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F02AtanDown ^ 2)) = N3.frac (-18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F02AtanH3 = N3.frac (13000134069457588883239651339900714774585219481885) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_37f74da9afe7a6d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F02AtanH4 = N3.frac (1193909937927904390674757) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7f9b327ff8bcb9b2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-18352744283774736038401 : Int) * (1193909937927904390674757 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-21911523788648197227644593506547486045453343557 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F02AtanDown ^ 2)) * q11EdgeS004G003082F02AtanH4) = N3.frac (-21911523788648197227644593506547486045453343557) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-21911523788648197227644593506547486045453343557 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13000134069457588883239651339900714774585219481885 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082F02AtanDown ^ 2)) * q11EdgeS004G003082F02AtanH4)) = N3.frac (13000134069457588883239651339900714774585219481885) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13000134069457588883239651339900714774585219481885 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13000134069457588883239651339900714774585219481885 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082F02AtanDown ^ 2)) * q11EdgeS004G003082F02AtanH4)) = q11EdgeS004G003082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F02AtanDown ^ 2) 3 2 q11EdgeS004G003082F02AtanH4 q11EdgeS004G003082F02AtanH3 q11EdgeS004G003082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d6330656fc57f9f6 : q11EdgeS004G003082F02AtanH2 = N3.frac (110118424399880497955470271003656053706668297044126016569297092328015716463) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G003082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F02AtanH2_exact : hsum (-q11EdgeS004G003082F02AtanDown ^ 2) 2 4 = q11EdgeS004G003082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G003082F02AtanDown = N3.frac (135472300799) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135472300799 : Int) * (135472300799 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18352744283774736038401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanDown) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F02AtanDown ^ 2) = (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanDown) := pow_two q11EdgeS004G003082F02AtanDown
  have hBridge8 : (q11EdgeS004G003082F02AtanDown ^ 2) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F02AtanDown ^ 2)) = N3.frac (-18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F02AtanH2 = N3.frac (110118424399880497955470271003656053706668297044126016569297092328015716463) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d6330656fc57f9f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F02AtanH3 = N3.frac (13000134069457588883239651339900714774585219481885) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_37f74da9afe7a6d0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-18352744283774736038401 : Int) * (13000134069457588883239651339900714774585219481885 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-238588136231542961655494308629562558092637691807595558472819670683865885 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F02AtanDown ^ 2)) * q11EdgeS004G003082F02AtanH3) = N3.frac (-238588136231542961655494308629562558092637691807595558472819670683865885) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-238588136231542961655494308629562558092637691807595558472819670683865885 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110118424399880497955470271003656053706668297044126016569297092328015716463 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082F02AtanDown ^ 2)) * q11EdgeS004G003082F02AtanH3)) = N3.frac (110118424399880497955470271003656053706668297044126016569297092328015716463) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110118424399880497955470271003656053706668297044126016569297092328015716463 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110118424399880497955470271003656053706668297044126016569297092328015716463 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082F02AtanDown ^ 2)) * q11EdgeS004G003082F02AtanH3)) = q11EdgeS004G003082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F02AtanDown ^ 2) 2 3 q11EdgeS004G003082F02AtanH3 q11EdgeS004G003082F02AtanH2 q11EdgeS004G003082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a17626c9aeafe55f : q11EdgeS004G003082F02AtanH1 = N3.frac (222257663487752371424867305510220322503656274946658725806947091048417243491517370294784208832444817) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G003082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F02AtanH1_exact : hsum (-q11EdgeS004G003082F02AtanDown ^ 2) 1 5 = q11EdgeS004G003082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G003082F02AtanDown = N3.frac (135472300799) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135472300799 : Int) * (135472300799 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18352744283774736038401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanDown) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F02AtanDown ^ 2) = (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanDown) := pow_two q11EdgeS004G003082F02AtanDown
  have hBridge8 : (q11EdgeS004G003082F02AtanDown ^ 2) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F02AtanDown ^ 2)) = N3.frac (-18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F02AtanH1 = N3.frac (222257663487752371424867305510220322503656274946658725806947091048417243491517370294784208832444817) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a17626c9aeafe55f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F02AtanH2 = N3.frac (110118424399880497955470271003656053706668297044126016569297092328015716463) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d6330656fc57f9f6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-18352744283774736038401 : Int) * (110118424399880497955470271003656053706668297044126016569297092328015716463 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-2020975283943187226609973637582649529627699900789815037492277772915827715449887457626810295895663 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F02AtanDown ^ 2)) * q11EdgeS004G003082F02AtanH2) = N3.frac (-2020975283943187226609973637582649529627699900789815037492277772915827715449887457626810295895663) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-2020975283943187226609973637582649529627699900789815037492277772915827715449887457626810295895663 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (222257663487752371424867305510220322503656274946658725806947091048417243491517370294784208832444817 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082F02AtanDown ^ 2)) * q11EdgeS004G003082F02AtanH2)) = N3.frac (222257663487752371424867305510220322503656274946658725806947091048417243491517370294784208832444817) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (222257663487752371424867305510220322503656274946658725806947091048417243491517370294784208832444817 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (222257663487752371424867305510220322503656274946658725806947091048417243491517370294784208832444817 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082F02AtanDown ^ 2)) * q11EdgeS004G003082F02AtanH2)) = q11EdgeS004G003082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F02AtanDown ^ 2) 1 4 q11EdgeS004G003082F02AtanH2 q11EdgeS004G003082F02AtanH1 q11EdgeS004G003082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0d25ed2c276ea8ce : q11EdgeS004G003082F02AtanH0 = N3.frac (809329673534276229544712349318891035180069835343907876229362205314558268202374350106761576601164628706695746589297434995823) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G003082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F02AtanH0_exact : hsum (-q11EdgeS004G003082F02AtanDown ^ 2) 0 6 = q11EdgeS004G003082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G003082F02AtanDown = N3.frac (135472300799) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135472300799 : Int) * (135472300799 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18352744283774736038401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanDown) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F02AtanDown ^ 2) = (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanDown) := pow_two q11EdgeS004G003082F02AtanDown
  have hBridge8 : (q11EdgeS004G003082F02AtanDown ^ 2) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F02AtanDown ^ 2)) = N3.frac (-18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F02AtanH0 = N3.frac (809329673534276229544712349318891035180069835343907876229362205314558268202374350106761576601164628706695746589297434995823) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0d25ed2c276ea8ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F02AtanH1 = N3.frac (222257663487752371424867305510220322503656274946658725806947091048417243491517370294784208832444817) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a17626c9aeafe55f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-18352744283774736038401 : Int) * (222257663487752371424867305510220322503656274946658725806947091048417243491517370294784208832444817 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-4079038063099976196902189862057705233787489397297530312295491995745732732930626201576709682078788195613752582118025417617 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F02AtanDown ^ 2)) * q11EdgeS004G003082F02AtanH1) = N3.frac (-4079038063099976196902189862057705233787489397297530312295491995745732732930626201576709682078788195613752582118025417617) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-4079038063099976196902189862057705233787489397297530312295491995745732732930626201576709682078788195613752582118025417617 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (809329673534276229544712349318891035180069835343907876229362205314558268202374350106761576601164628706695746589297434995823 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082F02AtanDown ^ 2)) * q11EdgeS004G003082F02AtanH1)) = N3.frac (809329673534276229544712349318891035180069835343907876229362205314558268202374350106761576601164628706695746589297434995823) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (809329673534276229544712349318891035180069835343907876229362205314558268202374350106761576601164628706695746589297434995823 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (809329673534276229544712349318891035180069835343907876229362205314558268202374350106761576601164628706695746589297434995823 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082F02AtanDown ^ 2)) * q11EdgeS004G003082F02AtanH1)) = q11EdgeS004G003082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F02AtanDown ^ 2) 0 5 q11EdgeS004G003082F02AtanH1 q11EdgeS004G003082F02AtanH0 q11EdgeS004G003082F02AtanH1_exact hBridge33
theorem q11EdgeS004G003082F02AtanP0_exact : (q11EdgeS004G003082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G003082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G003082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_14af94730f4e366b : q11EdgeS004G003082F02AtanP1 = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G003082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F02AtanP1_exact : (q11EdgeS004G003082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G003082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G003082F02AtanP1 = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_14af94730f4e366b
  have hBridge2 : q11EdgeS004G003082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082F02AtanDown = N3.frac (135472300799) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135472300799 : Int) * (135472300799 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18352744283774736038401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanDown) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F02AtanDown ^ 2) = (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanDown) := pow_two q11EdgeS004G003082F02AtanDown
  have hBridge10 : (q11EdgeS004G003082F02AtanDown ^ 2) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (18352744283774736038401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18352744283774736038401 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F02AtanP0 * (q11EdgeS004G003082F02AtanDown ^ 2)) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18352744283774736038401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (18352744283774736038401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F02AtanP0 * (q11EdgeS004G003082F02AtanDown ^ 2)) = q11EdgeS004G003082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F02AtanDown ^ 2) 0 q11EdgeS004G003082F02AtanP0 q11EdgeS004G003082F02AtanP1 q11EdgeS004G003082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e18368c257a25a70 : q11EdgeS004G003082F02AtanP2 = N3.frac (336823222745626248888796258352163275746636801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G003082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F02AtanP2_exact : (q11EdgeS004G003082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G003082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G003082F02AtanP2 = N3.frac (336823222745626248888796258352163275746636801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e18368c257a25a70
  have hBridge2 : q11EdgeS004G003082F02AtanP1 = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_14af94730f4e366b
  have hBridge3 : q11EdgeS004G003082F02AtanDown = N3.frac (135472300799) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135472300799 : Int) * (135472300799 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18352744283774736038401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanDown) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F02AtanDown ^ 2) = (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanDown) := pow_two q11EdgeS004G003082F02AtanDown
  have hBridge10 : (q11EdgeS004G003082F02AtanDown ^ 2) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18352744283774736038401 : Int) * (18352744283774736038401 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (336823222745626248888796258352163275746636801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F02AtanP1 * (q11EdgeS004G003082F02AtanDown ^ 2)) = N3.frac (336823222745626248888796258352163275746636801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (336823222745626248888796258352163275746636801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (336823222745626248888796258352163275746636801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F02AtanP1 * (q11EdgeS004G003082F02AtanDown ^ 2)) = q11EdgeS004G003082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F02AtanDown ^ 2) 1 q11EdgeS004G003082F02AtanP1 q11EdgeS004G003082F02AtanP2 q11EdgeS004G003082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dee92514f9497a32 : q11EdgeS004G003082F02AtanP3 = N3.frac (6181630475887376791779994707438359601231027790610427043606135795201) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G003082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F02AtanP3_exact : (q11EdgeS004G003082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G003082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G003082F02AtanP3 = N3.frac (6181630475887376791779994707438359601231027790610427043606135795201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dee92514f9497a32
  have hBridge2 : q11EdgeS004G003082F02AtanP2 = N3.frac (336823222745626248888796258352163275746636801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e18368c257a25a70
  have hBridge3 : q11EdgeS004G003082F02AtanDown = N3.frac (135472300799) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135472300799 : Int) * (135472300799 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18352744283774736038401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanDown) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F02AtanDown ^ 2) = (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanDown) := pow_two q11EdgeS004G003082F02AtanDown
  have hBridge10 : (q11EdgeS004G003082F02AtanDown ^ 2) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (336823222745626248888796258352163275746636801 : Int) * (18352744283774736038401 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6181630475887376791779994707438359601231027790610427043606135795201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F02AtanP2 * (q11EdgeS004G003082F02AtanDown ^ 2)) = N3.frac (6181630475887376791779994707438359601231027790610427043606135795201) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6181630475887376791779994707438359601231027790610427043606135795201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6181630475887376791779994707438359601231027790610427043606135795201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F02AtanP2 * (q11EdgeS004G003082F02AtanDown ^ 2)) = q11EdgeS004G003082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F02AtanDown ^ 2) 2 q11EdgeS004G003082F02AtanP2 q11EdgeS004G003082F02AtanP3 q11EdgeS004G003082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9842a5a6511b5644 : q11EdgeS004G003082F02AtanP4 = N3.frac (113449883380749755672955053911417233907196446770699404597990158412383063708833062607513601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G003082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F02AtanP4_exact : (q11EdgeS004G003082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G003082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G003082F02AtanP4 = N3.frac (113449883380749755672955053911417233907196446770699404597990158412383063708833062607513601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9842a5a6511b5644
  have hBridge2 : q11EdgeS004G003082F02AtanP3 = N3.frac (6181630475887376791779994707438359601231027790610427043606135795201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dee92514f9497a32
  have hBridge3 : q11EdgeS004G003082F02AtanDown = N3.frac (135472300799) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135472300799 : Int) * (135472300799 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18352744283774736038401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanDown) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F02AtanDown ^ 2) = (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanDown) := pow_two q11EdgeS004G003082F02AtanDown
  have hBridge10 : (q11EdgeS004G003082F02AtanDown ^ 2) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6181630475887376791779994707438359601231027790610427043606135795201 : Int) * (18352744283774736038401 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (113449883380749755672955053911417233907196446770699404597990158412383063708833062607513601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F02AtanP3 * (q11EdgeS004G003082F02AtanDown ^ 2)) = N3.frac (113449883380749755672955053911417233907196446770699404597990158412383063708833062607513601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113449883380749755672955053911417233907196446770699404597990158412383063708833062607513601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (113449883380749755672955053911417233907196446770699404597990158412383063708833062607513601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F02AtanP3 * (q11EdgeS004G003082F02AtanDown ^ 2)) = q11EdgeS004G003082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F02AtanDown ^ 2) 3 q11EdgeS004G003082F02AtanP3 q11EdgeS004G003082F02AtanP4 q11EdgeS004G003082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b9baae691b2ae494 : q11EdgeS004G003082F02AtanP5 = N3.frac (2082116698710965503887930197803933302262236108409526255302863119455383968223506844810874834672686177375465792001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G003082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F02AtanP5_exact : (q11EdgeS004G003082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G003082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G003082F02AtanP5 = N3.frac (2082116698710965503887930197803933302262236108409526255302863119455383968223506844810874834672686177375465792001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b9baae691b2ae494
  have hBridge2 : q11EdgeS004G003082F02AtanP4 = N3.frac (113449883380749755672955053911417233907196446770699404597990158412383063708833062607513601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9842a5a6511b5644
  have hBridge3 : q11EdgeS004G003082F02AtanDown = N3.frac (135472300799) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135472300799 : Int) * (135472300799 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18352744283774736038401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanDown) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F02AtanDown ^ 2) = (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanDown) := pow_two q11EdgeS004G003082F02AtanDown
  have hBridge10 : (q11EdgeS004G003082F02AtanDown ^ 2) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (113449883380749755672955053911417233907196446770699404597990158412383063708833062607513601 : Int) * (18352744283774736038401 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2082116698710965503887930197803933302262236108409526255302863119455383968223506844810874834672686177375465792001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F02AtanP4 * (q11EdgeS004G003082F02AtanDown ^ 2)) = N3.frac (2082116698710965503887930197803933302262236108409526255302863119455383968223506844810874834672686177375465792001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2082116698710965503887930197803933302262236108409526255302863119455383968223506844810874834672686177375465792001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2082116698710965503887930197803933302262236108409526255302863119455383968223506844810874834672686177375465792001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F02AtanP4 * (q11EdgeS004G003082F02AtanDown ^ 2)) = q11EdgeS004G003082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F02AtanDown ^ 2) 4 q11EdgeS004G003082F02AtanP4 q11EdgeS004G003082F02AtanP5 q11EdgeS004G003082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_97f576932d97a86f : q11EdgeS004G003082F02AtanP6 = N3.frac (38212555340419596463537327128269101872532800302139379698604911081078880887983451916525957900939995691578086483189400643509948614630401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G003082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F02AtanP6_exact : (q11EdgeS004G003082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G003082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G003082F02AtanP6 = N3.frac (38212555340419596463537327128269101872532800302139379698604911081078880887983451916525957900939995691578086483189400643509948614630401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_97f576932d97a86f
  have hBridge2 : q11EdgeS004G003082F02AtanP5 = N3.frac (2082116698710965503887930197803933302262236108409526255302863119455383968223506844810874834672686177375465792001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b9baae691b2ae494
  have hBridge3 : q11EdgeS004G003082F02AtanDown = N3.frac (135472300799) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135472300799 : Int) * (135472300799 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18352744283774736038401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanDown) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F02AtanDown ^ 2) = (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanDown) := pow_two q11EdgeS004G003082F02AtanDown
  have hBridge10 : (q11EdgeS004G003082F02AtanDown ^ 2) = N3.frac (18352744283774736038401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2082116698710965503887930197803933302262236108409526255302863119455383968223506844810874834672686177375465792001 : Int) * (18352744283774736038401 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (38212555340419596463537327128269101872532800302139379698604911081078880887983451916525957900939995691578086483189400643509948614630401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F02AtanP5 * (q11EdgeS004G003082F02AtanDown ^ 2)) = N3.frac (38212555340419596463537327128269101872532800302139379698604911081078880887983451916525957900939995691578086483189400643509948614630401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38212555340419596463537327128269101872532800302139379698604911081078880887983451916525957900939995691578086483189400643509948614630401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (38212555340419596463537327128269101872532800302139379698604911081078880887983451916525957900939995691578086483189400643509948614630401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F02AtanP5 * (q11EdgeS004G003082F02AtanDown ^ 2)) = q11EdgeS004G003082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F02AtanDown ^ 2) 5 q11EdgeS004G003082F02AtanP5 q11EdgeS004G003082F02AtanP6 q11EdgeS004G003082F02AtanP5_exact hBridge19
def q11EdgeS004G003082F02AtanSeries : QI := ⟨((1723133699085545926062362761647291445441396611815008098247813694410288287760806326670287697543595803728216764164695925467027400229943073547795875460606997906491 : Rat) / (4095 * 2 ^ 520)), ((1723133699101590834334473477006238077109659388650857410379497642474800722949492000791089645204207530513205848643538332004689466791445578481500814089319910128581 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS004G003082F02AtanShifted : QI := ⟨((1723133699085545926062362761647291445441396611815008098247813694410288287760806326670287697543595803728216764164695925467027400229943073547795875460606997906491 : Rat) / (4095 * 2 ^ 520)), ((1723133699101590834334473477006238077109659388650857410379497642474800722949492000791089645204207530513205848643538332004689466791445578481500814089319910128581 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS004G003082F02AtanPositive : QI := ⟨((388249705284299748352664856082321967515990718751136444628391124278862440106165392081789935380601515265516232681094648900797446794671386464620908378392934669646518762641468687 : Rat) / (78105926513671875 * 2 ^ 520)), ((388249705284605780692569432982890619642787250166435766283540198679759075625524246257056467248594779094148468948186667935073305436283874071010144351386022654935543623302599409 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS004G003082F02AtanValue : QI := ⟨((1592315884553 : Rat) / 1099511627776), ((398078971139 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_e409f7df0f71074a : q11EdgeS004G003082F02AtanSeries.lo = N3.frac (1723133699085545926062362761647291445441396611815008098247813694410288287760806326670287697543595803728216764164695925467027400229943073547795875460606997906491) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ff3da5ffc5ab238 : q11EdgeS004G003082F02AtanSeries.hi = N3.frac (1723133699101590834334473477006238077109659388650857410379497642474800722949492000791089645204207530513205848643538332004689466791445578481500814089319910128581) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F02AtanSeries_exact : atser q11EdgeS004G003082F02AtanRatio = q11EdgeS004G003082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G003082F02AtanRatio q11EdgeS004G003082F02AtanDown q11EdgeS004G003082F02AtanUp q11EdgeS004G003082F02AtanH0 q11EdgeS004G003082F02AtanP6 q11EdgeS004G003082F02AtanSeries
    q11EdgeS004G003082F02AtanDown_exact q11EdgeS004G003082F02AtanUp_exact q11EdgeS004G003082F02AtanH0_exact q11EdgeS004G003082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F02AtanDown = N3.frac (135472300799) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G003082F02AtanUp = N3.frac (529188675) (4294967296) := rfl
  have hBridge6 : q11EdgeS004G003082F02AtanH0 = N3.frac (809329673534276229544712349318891035180069835343907876229362205314558268202374350106761576601164628706695746589297434995823) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0d25ed2c276ea8ce
  have hBridge7 : q11EdgeS004G003082F02AtanP6 = N3.frac (38212555340419596463537327128269101872532800302139379698604911081078880887983451916525957900939995691578086483189400643509948614630401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_97f576932d97a86f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (135472300799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135472300799 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G003082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (135472300799 : Int) * (809329673534276229544712349318891035180069835343907876229362205314558268202374350106761576601164628706695746589297434995823 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (109641752978591938805636842206858769091018911863536289420689418594295834123724574963665342069088454633872636527319180427833282764562577 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanH0) = N3.frac (109641752978591938805636842206858769091018911863536289420689418594295834123724574963665342069088454633872636527319180427833282764562577) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (135472300799 : Int) * (38212555340419596463537327128269101872532800302139379698604911081078880887983451916525957900939995691578086483189400643509948614630401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5176742791375757414982525416285334625093337678525224129752678474634566429103186422569957607847753741179230563047470540866103925870243016481990399 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanP6) = N3.frac (5176742791375757414982525416285334625093337678525224129752678474634566429103186422569957607847753741179230563047470540866103925870243016481990399) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5176742791375757414982525416285334625093337678525224129752678474634566429103186422569957607847753741179230563047470540866103925870243016481990399 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5176742791375757414982525416285334625093337678525224129752678474634566429103186422569957607847753741179230563047470540866103925870243016481990399 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanP6) / (13 : Rat)) = N3.frac (5176742791375757414982525416285334625093337678525224129752678474634566429103186422569957607847753741179230563047470540866103925870243016481990399) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((109641752978591938805636842206858769091018911863536289420689418594295834123724574963665342069088454633872636527319180427833282764562577 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5176742791375757414982525416285334625093337678525224129752678474634566429103186422569957607847753741179230563047470540866103925870243016481990399 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1723133699085545926062362761647291445441396611815008098247813694410288287760806326670287697543595803728216764164695925467027400229943073547795875460606997906491 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanH0) - ((q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanP6) / (13 : Rat))) = N3.frac (1723133699085545926062362761647291445441396611815008098247813694410288287760806326670287697543595803728216764164695925467027400229943073547795875460606997906491) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((109641752978591938805636842206858769091018911863536289420689418594295834123724574963665342069088454633872636527319180427833282764562577 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5176742791375757414982525416285334625093337678525224129752678474634566429103186422569957607847753741179230563047470540866103925870243016481990399 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1723133699088807274020929488818730436453656372628816900985284585612032475199826103520622704989814877021160849021638840721747306670688719021094128560990651857861 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanH0) + ((q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanP6) / (13 : Rat))) = N3.frac (1723133699088807274020929488818730436453656372628816900985284585612032475199826103520622704989814877021160849021638840721747306670688719021094128560990651857861) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((529188675 : Int) * 1099511627776 - (135472300799 : Int) * 4294967296) * (1099511627776 : Int) = (1 : Int) * 4294967296 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G003082F02AtanUp - q11EdgeS004G003082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((1723133699088807274020929488818730436453656372628816900985284585612032475199826103520622704989814877021160849021638840721747306670688719021094128560990651857861 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1723133699101590834334473477006238077109659388650857410379497642474800722949492000791089645204207530513205848643538332004689466791445578481500814089319910128581 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanH0) + ((q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G003082F02AtanUp - q11EdgeS004G003082F02AtanDown)) = N3.frac (1723133699101590834334473477006238077109659388650857410379497642474800722949492000791089645204207530513205848643538332004689466791445578481500814089319910128581) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G003082F02AtanSeries.lo = N3.frac (1723133699085545926062362761647291445441396611815008098247813694410288287760806326670287697543595803728216764164695925467027400229943073547795875460606997906491) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e409f7df0f71074a
  have hBridge52 : q11EdgeS004G003082F02AtanSeries.hi = N3.frac (1723133699101590834334473477006238077109659388650857410379497642474800722949492000791089645204207530513205848643538332004689466791445578481500814089319910128581) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ff3da5ffc5ab238
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (1723133699085545926062362761647291445441396611815008098247813694410288287760806326670287697543595803728216764164695925467027400229943073547795875460606997906491 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1723133699085545926062362761647291445441396611815008098247813694410288287760806326670287697543595803728216764164695925467027400229943073547795875460606997906491 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanH0) - ((q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanP6) / (13 : Rat))) = q11EdgeS004G003082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (1723133699101590834334473477006238077109659388650857410379497642474800722949492000791089645204207530513205848643538332004689466791445578481500814089319910128581 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1723133699101590834334473477006238077109659388650857410379497642474800722949492000791089645204207530513205848643538332004689466791445578481500814089319910128581 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanH0) + ((q11EdgeS004G003082F02AtanDown * q11EdgeS004G003082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G003082F02AtanUp - q11EdgeS004G003082F02AtanDown)) = q11EdgeS004G003082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_455bbdd0291063a9 : q11EdgeS004G003082F02AtanShifted.lo = N3.frac (1723133699085545926062362761647291445441396611815008098247813694410288287760806326670287697543595803728216764164695925467027400229943073547795875460606997906491) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b76255df2551845d : q11EdgeS004G003082F02AtanShifted.hi = N3.frac (1723133699101590834334473477006238077109659388650857410379497642474800722949492000791089645204207530513205848643538332004689466791445578481500814089319910128581) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F02AtanShifted_exact : atanS q11EdgeS004G003082F02AtanReduced = q11EdgeS004G003082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G003082F02AtanReduced q11EdgeS004G003082F02AtanRatio q11EdgeS004G003082F02AtanIndex q11EdgeS004G003082F02AtanSeries q11EdgeS004G003082F02AtanShifted
    q11EdgeS004G003082F02AtanIndex_exact q11EdgeS004G003082F02AtanRatio_exact q11EdgeS004G003082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F02AtanSeries.lo = N3.frac (1723133699085545926062362761647291445441396611815008098247813694410288287760806326670287697543595803728216764164695925467027400229943073547795875460606997906491) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e409f7df0f71074a
  have hBridge5 : q11EdgeS004G003082F02AtanSeries.hi = N3.frac (1723133699101590834334473477006238077109659388650857410379497642474800722949492000791089645204207530513205848643538332004689466791445578481500814089319910128581) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ff3da5ffc5ab238
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1723133699085545926062362761647291445441396611815008098247813694410288287760806326670287697543595803728216764164695925467027400229943073547795875460606997906491 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1723133699085545926062362761647291445441396611815008098247813694410288287760806326670287697543595803728216764164695925467027400229943073547795875460606997906491 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G003082F02AtanSeries.lo) = N3.frac (1723133699085545926062362761647291445441396611815008098247813694410288287760806326670287697543595803728216764164695925467027400229943073547795875460606997906491) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1723133699101590834334473477006238077109659388650857410379497642474800722949492000791089645204207530513205848643538332004689466791445578481500814089319910128581 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1723133699101590834334473477006238077109659388650857410379497642474800722949492000791089645204207530513205848643538332004689466791445578481500814089319910128581 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G003082F02AtanSeries.hi) = N3.frac (1723133699101590834334473477006238077109659388650857410379497642474800722949492000791089645204207530513205848643538332004689466791445578481500814089319910128581) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G003082F02AtanShifted.lo = N3.frac (1723133699085545926062362761647291445441396611815008098247813694410288287760806326670287697543595803728216764164695925467027400229943073547795875460606997906491) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_455bbdd0291063a9
  have hBridge17 : q11EdgeS004G003082F02AtanShifted.hi = N3.frac (1723133699101590834334473477006238077109659388650857410379497642474800722949492000791089645204207530513205848643538332004689466791445578481500814089319910128581) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b76255df2551845d
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (1723133699085545926062362761647291445441396611815008098247813694410288287760806326670287697543595803728216764164695925467027400229943073547795875460606997906491 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1723133699085545926062362761647291445441396611815008098247813694410288287760806326670287697543595803728216764164695925467027400229943073547795875460606997906491 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G003082F02AtanSeries.lo) = q11EdgeS004G003082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (1723133699101590834334473477006238077109659388650857410379497642474800722949492000791089645204207530513205848643538332004689466791445578481500814089319910128581 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1723133699101590834334473477006238077109659388650857410379497642474800722949492000791089645204207530513205848643538332004689466791445578481500814089319910128581 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G003082F02AtanSeries.hi) = q11EdgeS004G003082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G003082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a6e8720d853d1af7 : q11EdgeS004G003082F02AtanPositive.lo = N3.frac (388249705284299748352664856082321967515990718751136444628391124278862440106165392081789935380601515265516232681094648900797446794671386464620908378392934669646518762641468687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_753f7a677b0a0aef : q11EdgeS004G003082F02AtanPositive.hi = N3.frac (388249705284605780692569432982890619642787250166435766283540198679759075625524246257056467248594779094148468948186667935073305436283874071010144351386022654935543623302599409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G003082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F02AtanPositive_exact : atanP q11EdgeS004G003082F02AtanMagnitude = q11EdgeS004G003082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G003082F02AtanMagnitude q11EdgeS004G003082F02AtanReduced q11EdgeS004G003082F02AtanShifted q11EdgeS004G003082F02AtanPositive
    q11EdgeS004G003082F02AtanReduced_exact q11EdgeS004G003082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F02AtanMagnitude = N3.frac (1016417909250012351709) (125234212410000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt7 : (1 : Int) * 125234212410000000000 < (1016417909250012351709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 891183696840012351708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G003082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G003082F02AtanShifted.lo = N3.frac (1723133699085545926062362761647291445441396611815008098247813694410288287760806326670287697543595803728216764164695925467027400229943073547795875460606997906491) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_455bbdd0291063a9
  have hBridge24 : q11EdgeS004G003082F02AtanShifted.hi = N3.frac (1723133699101590834334473477006238077109659388650857410379497642474800722949492000791089645204207530513205848643538332004689466791445578481500814089319910128581) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b76255df2551845d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (1723133699101590834334473477006238077109659388650857410379497642474800722949492000791089645204207530513205848643538332004689466791445578481500814089319910128581 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (388249705284299748352664856082321967515990718751136444628391124278862440106165392081789935380601515265516232681094648900797446794671386464620908378392934669646518762641468687 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082F02AtanShifted.hi) = N3.frac (388249705284299748352664856082321967515990718751136444628391124278862440106165392081789935380601515265516232681094648900797446794671386464620908378392934669646518762641468687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (1723133699085545926062362761647291445441396611815008098247813694410288287760806326670287697543595803728216764164695925467027400229943073547795875460606997906491 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (388249705284605780692569432982890619642787250166435766283540198679759075625524246257056467248594779094148468948186667935073305436283874071010144351386022654935543623302599409 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082F02AtanShifted.lo) = N3.frac (388249705284605780692569432982890619642787250166435766283540198679759075625524246257056467248594779094148468948186667935073305436283874071010144351386022654935543623302599409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G003082F02AtanPositive.lo = N3.frac (388249705284299748352664856082321967515990718751136444628391124278862440106165392081789935380601515265516232681094648900797446794671386464620908378392934669646518762641468687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6e8720d853d1af7
  have hBridge46 : q11EdgeS004G003082F02AtanPositive.hi = N3.frac (388249705284605780692569432982890619642787250166435766283540198679759075625524246257056467248594779094148468948186667935073305436283874071010144351386022654935543623302599409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_753f7a677b0a0aef
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (388249705284299748352664856082321967515990718751136444628391124278862440106165392081789935380601515265516232681094648900797446794671386464620908378392934669646518762641468687 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (388249705284299748352664856082321967515990718751136444628391124278862440106165392081789935380601515265516232681094648900797446794671386464620908378392934669646518762641468687 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082F02AtanShifted.hi) = q11EdgeS004G003082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (388249705284605780692569432982890619642787250166435766283540198679759075625524246257056467248594779094148468948186667935073305436283874071010144351386022654935543623302599409 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (388249705284605780692569432982890619642787250166435766283540198679759075625524246257056467248594779094148468948186667935073305436283874071010144351386022654935543623302599409 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082F02AtanShifted.lo) = q11EdgeS004G003082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G003082F02AtanValue_exact : atanI q11EdgeS004G003082F02AtanArgument = q11EdgeS004G003082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G003082F02AtanArgument q11EdgeS004G003082F02AtanMagnitude q11EdgeS004G003082F02AtanPositive q11EdgeS004G003082F02AtanValue
    q11EdgeS004G003082F02AtanMagnitude_exact q11EdgeS004G003082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F02AtanArgument = N3.frac (1016417909250012351709) (125234212410000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt7 : (0 : Int) * 125234212410000000000 ≤ (1016417909250012351709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016417909250012351709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G003082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082F02AtanPositive.lo = N3.frac (388249705284299748352664856082321967515990718751136444628391124278862440106165392081789935380601515265516232681094648900797446794671386464620908378392934669646518762641468687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6e8720d853d1af7
  have hBridge10 : q11EdgeS004G003082F02AtanPositive.hi = N3.frac (388249705284605780692569432982890619642787250166435766283540198679759075625524246257056467248594779094148468948186667935073305436283874071010144351386022654935543623302599409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_753f7a677b0a0aef
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1592315884553 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (388249705284299748352664856082321967515990718751136444628391124278862440106165392081789935380601515265516232681094648900797446794671386464620908378392934669646518762641468687 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 253190615661714362006698961007733851333855498250916280989503767626486488576665210994510826879235081776747202910286480014089933706958630911833339745867460043646613522703450112 rfl
  have hInt13 : (388249705284299748352664856082321967515990718751136444628391124278862440106165392081789935380601515265516232681094648900797446794671386464620908378392934669646518762641468687 : Int) * 1099511627776 < ((1592315884553 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14900075124979657147381275162446519232687485320010725269177795420586869348877635050428993682256468693910416519760689801564959604149382779234266663702434356353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS004G003082F02AtanPositive.lo) = N3.frac (1592315884553) 1099511627776 := root129_rdn_cert (1592315884553 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1592315884556 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (388249705284605780692569432982890619642787250166435766283540198679759075625524246257056467248594779094148468948186667935073305436283874071010144351386022654935543623302599409 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 53495350288905792155346088639711714987247754430627594941732355344372686851097971736082652578703994532799714405217012842202604594397426040303472428651737616898041201645584383 rfl
  have hInt17 : (388249705284605780692569432982890619642787250166435766283540198679759075625524246257056467248594779094148468948186667935073305436283874071010144351386022654935543623302599409 : Int) * 1099511627776 ≤ (1592315884556 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 214595340497788226998734147530468655579295229140299411316949207702700671074444874308857167982787555937857905024830156973452288716710587650764133980918156783101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS004G003082F02AtanPositive.hi) = N3.frac (1592315884556) 1099511627776 := root129_rup_cert (1592315884556 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G003082F02AtanValue.lo = N3.frac (1592315884553) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G003082F02AtanValue.hi = N3.frac (398078971139) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1592315884553 : Int) * 1099511627776 = (1592315884553 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G003082F02AtanPositive.lo) = q11EdgeS004G003082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1592315884556 : Int) * 274877906944 = (398078971139 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G003082F02AtanPositive.hi) = q11EdgeS004G003082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G003082F02 : EV := ⟨⟨((3845176831707 : Rat) / 1099511627776), ((3845176832781 : Rat) / 1099511627776)⟩, ⟨((1716503981967 : Rat) / 1099511627776), ((3433007964387 : Rat) / 2199023255552)⟩, ⟨((1592315884553 : Rat) / 1099511627776), ((398078971139 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G003082F02AtU_exact : edge q11EdgeS004G003082F02U q11EdgeS004G003082Y = q11EdgeS004G003082F02 := by
  refine q11Edge082_exact q11EdgeS004G003082F02U q11EdgeS004G003082Y q11EdgeS004G003082F02LogArgument q11EdgeS004G003082F02AtanArgument q11EdgeS004G003082F02LogValue q11EdgeS004G003082F02AtanValue q11EdgeS004G003082F02
    q11EdgeS004G003082F02LogArgument_exact q11EdgeS004G003082F02AtanArgument_exact q11EdgeS004G003082F02LogValue_exact q11EdgeS004G003082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F02U = N3.frac (1016417909250012351709) (214953574453150205000) := rfl
  have hBridge5 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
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
  have hInt17 : 0 < (214953574453150205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214953574453150204999 rfl
  have hInt18 : (0 : Int) * 214953574453150205000 ≤ (1016417909250012351709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016417909250012351709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G003082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42990714890630041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42990714890630040 rfl
  have hInt22 : (0 : Int) * 42990714890630041 ≤ (25046842482000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25046842482000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G003082F02LogValue.lo = N3.frac (1716503981967) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G003082F02LogValue.hi = N3.frac (3433007964387) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1716503981967 : Int) * (1099511627776 : Int) = (1716503981967 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F02LogValue.lo) = N3.frac (1716503981967) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3433007964387 : Int) * (2199023255552 : Int) = (3433007964387 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F02LogValue.hi) = N3.frac (3433007964387) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G003082F02AtanValue.lo = N3.frac (1592315884553) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G003082F02AtanValue.hi = N3.frac (398078971139) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1716503981967 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (616992354191 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F02LogValue.lo) - (1 : Rat)) = N3.frac (616992354191) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (236343954543252790950578094080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1016417909250012351709 : Int) * (616992354191 : Int) * (236343954543252790950578094080000 : Int) = (627122078670059316076764192162419 : Int) * 214953574453150205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F02LogValue.lo) - (1 : Rat))) = N3.frac (627122078670059316076764192162419) (236343954543252790950578094080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25046842482000000 : Int) * (1592315884553 : Int) * (369287428973832485860278272 : Int) = (311581915171761624848015625 : Int) * 42990714890630041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G003082Y * q11EdgeS004G003082F02AtanValue.lo) = N3.frac (311581915171761624848015625) (369287428973832485860278272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (236343954543252790950578094080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (236343954543252790950578094080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((627122078670059316076764192162419 : Int) * 369287428973832485860278272 + (311581915171761624848015625 : Int) * 236343954543252790950578094080000) * (236343954543252790950578094080000 : Int) = (826534504379986755979494192162419 : Int) * 236343954543252790950578094080000 * 369287428973832485860278272 := rfl
  have hBridge57 : ((q11EdgeS004G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F02AtanValue.lo)) = N3.frac (826534504379986755979494192162419) (236343954543252790950578094080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3433007964387 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1233984708835 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F02LogValue.hi) - (1 : Rat)) = N3.frac (1233984708835) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (94537581817301116380231237632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1016417909250012351709 : Int) * (1233984708835 : Int) * (94537581817301116380231237632000 : Int) = (250848831560111189008756795929803 : Int) * 214953574453150205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F02LogValue.hi) - (1 : Rat))) = N3.frac (250848831560111189008756795929803) (94537581817301116380231237632000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (92321857243458121465069568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25046842482000000 : Int) * (398078971139 : Int) * (92321857243458121465069568 : Int) = (77895478793087165054671875 : Int) * 42990714890630041 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G003082Y * q11EdgeS004G003082F02AtanValue.hi) = N3.frac (77895478793087165054671875) (92321857243458121465069568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (94537581817301116380231237632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (92321857243458121465069568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (94537581817301116380231237632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((250848831560111189008756795929803 : Int) * 92321857243458121465069568 + (77895478793087165054671875 : Int) * 94537581817301116380231237632000) * (94537581817301116380231237632000 : Int) = (330613801844232446024740795929803 : Int) * 94537581817301116380231237632000 * 92321857243458121465069568 := rfl
  have hBridge77 : ((q11EdgeS004G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F02AtanValue.hi)) = N3.frac (330613801844232446024740795929803) (94537581817301116380231237632000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (236343954543252790950578094080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3845176831707 : Int) * 236343954543252790950578094080000 ≤ (826534504379986755979494192162419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 140644703006283887026483069190144 rfl
  have hInt80 : (826534504379986755979494192162419 : Int) * 1099511627776 < ((3845176831707 : Int)+1) * 236343954543252790950578094080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95699251536968903924095024889855 rfl
  have hBridge81 : (rdn ((q11EdgeS004G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F02AtanValue.lo))) = N3.frac (3845176831707) 1099511627776 := root129_rdn_cert (3845176831707 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (94537581817301116380231237632000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3845176832781 : Int)-1) * 94537581817301116380231237632000 < (330613801844232446024740795929803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33904235481084379418224784048127 rfl
  have hInt84 : (330613801844232446024740795929803 : Int) * 1099511627776 ≤ (3845176832781 : Int) * 94537581817301116380231237632000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60633346336216736962006453583872 rfl
  have hBridge85 : (rup ((q11EdgeS004G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F02AtanValue.hi))) = N3.frac (3845176832781) 1099511627776 := root129_rup_cert (3845176832781 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G003082F02.g.lo = N3.frac (3845176831707) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3845176831707 : Int) * 1099511627776 = (3845176831707 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F02AtanValue.lo))) = q11EdgeS004G003082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G003082F02.g.hi = N3.frac (3845176832781) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3845176832781 : Int) * 1099511627776 = (3845176832781 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F02AtanValue.hi))) = q11EdgeS004G003082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G003082F02.l.lo = N3.frac (1716503981967) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1716503981967 : Int) * 1099511627776 = (1716503981967 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F02LogValue.lo) = q11EdgeS004G003082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G003082F02.l.hi = N3.frac (3433007964387) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3433007964387 : Int) * 2199023255552 = (3433007964387 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F02LogValue.hi) = q11EdgeS004G003082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G003082F02.a.lo = N3.frac (1592315884553) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1592315884553 : Int) * 1099511627776 = (1592315884553 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G003082F02AtanValue.lo = q11EdgeS004G003082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G003082F02.a.hi = N3.frac (398078971139) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (398078971139 : Int) * 274877906944 = (398078971139 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G003082F02AtanValue.hi = q11EdgeS004G003082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G003082F02_exact : edge (q11EdgeS004G003082X + frequencyEdge 2) q11EdgeS004G003082Y = q11EdgeS004G003082F02 := by
  rw [q11EdgeS004G003082F02U_exact]
  exact q11EdgeS004G003082F02AtU_exact

end Li2Lean.P0.Q11Data
end
