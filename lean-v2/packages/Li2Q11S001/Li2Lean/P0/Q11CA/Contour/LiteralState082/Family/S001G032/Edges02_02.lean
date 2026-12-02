/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G032.Coordinates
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
def q11EdgeS001G032082P02U : Rat := ((9521926770202722879029 : Rat) / 5015492509685138605000)
def q11EdgeS001G032082P02LogArgument : Rat := ((91073310767302434509879009978341806567982841 : Rat) / 25155165114707730163477834798061346025000000)
def q11EdgeS001G032082P02AtanArgument : Rat := ((9521926770202722879029 : Rat) / 637354964050000000000)
theorem q11EdgeS001G032082P02U_exact : q11EdgeS001G032082X - pinnedEdge 2 = q11EdgeS001G032082P02U := by
  have hBridge1 : q11EdgeS001G032082X = N3.frac (12029673025045292181529) (5015492509685138605000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029673025045292181529 : Int) * 32 - (16 : Int) * 5015492509685138605000) * (5015492509685138605000 : Int) = (9521926770202722879029 : Int) * 5015492509685138605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G032082X - pinnedEdge 2) = N3.frac (9521926770202722879029) (5015492509685138605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G032082P02U = N3.frac (9521926770202722879029) (5015492509685138605000) := rfl
  have hInt9 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9521926770202722879029 : Int) * 5015492509685138605000 = (9521926770202722879029 : Int) * 5015492509685138605000 := rfl
  have hBridge12 : (q11EdgeS001G032082X - pinnedEdge 2) = q11EdgeS001G032082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G032082P02LogArgument_exact : q11EdgeS001G032082P02U ^ 2 + q11EdgeS001G032082Y ^ 2 = q11EdgeS001G032082P02LogArgument := by
  have hBridge1 : q11EdgeS001G032082P02U = N3.frac (9521926770202722879029) (5015492509685138605000) := rfl
  have hInt2 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9521926770202722879029 : Int) * (9521926770202722879029 : Int) * (25155165114707730163477834798061346025000000 : Int) = (90667089417103257717476509978341806567982841 : Int) * 5015492509685138605000 * 5015492509685138605000 := rfl
  have hBridge6 : (q11EdgeS001G032082P02U * q11EdgeS001G032082P02U) = N3.frac (90667089417103257717476509978341806567982841) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P02U ^ 2) = (q11EdgeS001G032082P02U * q11EdgeS001G032082P02U) := pow_two q11EdgeS001G032082P02U
  have hBridge8 : (q11EdgeS001G032082P02U ^ 2) = N3.frac (90667089417103257717476509978341806567982841) (25155165114707730163477834798061346025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt10 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006206604588309206539113391922453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127470992810000000 : Int) * (127470992810000000 : Int) * (1006206604588309206539113391922453841 : Int) = (16248854007967071696100000000000000 : Int) * 1003098501937027721 * 1003098501937027721 := rfl
  have hBridge14 : (q11EdgeS001G032082Y * q11EdgeS001G032082Y) = N3.frac (16248854007967071696100000000000000) (1006206604588309206539113391922453841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G032082Y ^ 2) = (q11EdgeS001G032082Y * q11EdgeS001G032082Y) := pow_two q11EdgeS001G032082Y
  have hBridge16 : (q11EdgeS001G032082Y ^ 2) = N3.frac (16248854007967071696100000000000000) (1006206604588309206539113391922453841) := hBridge15.trans hBridge14
  have hInt17 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006206604588309206539113391922453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((90667089417103257717476509978341806567982841 : Int) * 1006206604588309206539113391922453841 + (16248854007967071696100000000000000 : Int) * 25155165114707730163477834798061346025000000) * (25155165114707730163477834798061346025000000 : Int) = (91073310767302434509879009978341806567982841 : Int) * 25155165114707730163477834798061346025000000 * 1006206604588309206539113391922453841 := rfl
  have hBridge21 : ((q11EdgeS001G032082P02U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = N3.frac (91073310767302434509879009978341806567982841) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G032082P02LogArgument = N3.frac (91073310767302434509879009978341806567982841) (25155165114707730163477834798061346025000000) := rfl
  have hInt23 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91073310767302434509879009978341806567982841 : Int) * 25155165114707730163477834798061346025000000 = (91073310767302434509879009978341806567982841 : Int) * 25155165114707730163477834798061346025000000 := rfl
  have hBridge26 : ((q11EdgeS001G032082P02U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = q11EdgeS001G032082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G032082P02AtanArgument_exact : q11EdgeS001G032082P02U / q11EdgeS001G032082Y = q11EdgeS001G032082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G032082P02U = N3.frac (9521926770202722879029) (5015492509685138605000) := rfl
  have hBridge2 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (127470992810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9521926770202722879029 : Int) * 1003098501937027721 * (637354964050000000000 : Int) = (9521926770202722879029 : Int) * 5015492509685138605000 * (127470992810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G032082P02U / q11EdgeS001G032082Y) = N3.frac (9521926770202722879029) (637354964050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G032082P02AtanArgument = N3.frac (9521926770202722879029) (637354964050000000000) := rfl
  have hInt10 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9521926770202722879029 : Int) * 637354964050000000000 = (9521926770202722879029 : Int) * 637354964050000000000 := rfl
  have hBridge13 : (q11EdgeS001G032082P02U / q11EdgeS001G032082Y) = q11EdgeS001G032082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G032082P02LogK : Int := 2
def q11EdgeS001G032082P02LogDown : Rat := ((995184922381 : Rat) / 1099511627776)
def q11EdgeS001G032082P02LogUp : Rat := ((497592461191 : Rat) / 549755813888)
def q11EdgeS001G032082P02LogY : Rat := ((-104326705395 : Rat) / 2094696550157)
theorem q11EdgeS001G032082P02LogK_exact : logRed q11EdgeS001G032082P02LogArgument = q11EdgeS001G032082P02LogK := by
  have hBridge1 : q11EdgeS001G032082P02LogArgument = N3.frac (91073310767302434509879009978341806567982841) (25155165114707730163477834798061346025000000) := rfl
  have hInt2 : (25155165114707730163477834798061346025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10266226419533404804310804632131630186861239 : Int) * 91073310767302434509879009978341806567982841 + (37168479111552020569983767384633888323748216 : Int) * 25155165114707730163477834798061346025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G032082P02LogArgument.num = (91073310767302434509879009978341806567982841 : Int) ∧ q11EdgeS001G032082P02LogArgument.den = (25155165114707730163477834798061346025000000 : Nat) := N3.canonical hInt2 (-10266226419533404804310804632131630186861239) (37168479111552020569983767384633888323748216) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91073310767302434509879009978341806567982841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91073310767302434509879009978341806567982841 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91073310767302434509879009978341806567982841 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25155165114707730163477834798061346025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25155165114707730163477834798061346025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25155165114707730163477834798061346025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100620660458830920653911339192245384100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91073310767302434509879009978341806567982841 : Int) * 1 * (100620660458830920653911339192245384100000000 : Int) = (91073310767302434509879009978341806567982841 : Int) * 25155165114707730163477834798061346025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G032082P02LogArgument / pow2z (2 : Int)) = N3.frac (91073310767302434509879009978341806567982841) (100620660458830920653911339192245384100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100620660458830920653911339192245384100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100620660458830920653911339192245384099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (91073310767302434509879009978341806567982841 : Int) * 3 ≤ (4 : Int) * 100620660458830920653911339192245384100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129262709533416379086008326833956116696051477 rfl
  have hBridge42 : (q11EdgeS001G032082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100620660458830920653911339192245384100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100620660458830920653911339192245384099999999 rfl
  have hInt45 : (2 : Int) * 100620660458830920653911339192245384100000000 ≤ (91073310767302434509879009978341806567982841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71978611384245462221814351550534651503948523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G032082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G032082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G032082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91073310767302434509879009978341806567982841 : Int) - (Nat.log2 25155165114707730163477834798061346025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G032082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G032082P02LogDown_exact : rdn (q11EdgeS001G032082P02LogArgument / pow2z q11EdgeS001G032082P02LogK) = q11EdgeS001G032082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G032082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G032082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P02LogArgument = N3.frac (91073310767302434509879009978341806567982841) (25155165114707730163477834798061346025000000) := rfl
  have hInt10 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100620660458830920653911339192245384100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91073310767302434509879009978341806567982841 : Int) * 1 * (100620660458830920653911339192245384100000000 : Int) = (91073310767302434509879009978341806567982841 : Int) * 25155165114707730163477834798061346025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P02LogArgument / pow2z q11EdgeS001G032082P02LogK) = N3.frac (91073310767302434509879009978341806567982841) (100620660458830920653911339192245384100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100620660458830920653911339192245384100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (995184922381 : Int) * 100620660458830920653911339192245384100000000 ≤ (91073310767302434509879009978341806567982841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59601707479181156011460432211309970646991616 rfl
  have hInt18 : (91073310767302434509879009978341806567982841 : Int) * 1099511627776 < ((995184922381 : Int)+1) * 100620660458830920653911339192245384100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41018952979649764642450906980935413453008383 rfl
  have hBridge19 : (rdn (q11EdgeS001G032082P02LogArgument / pow2z q11EdgeS001G032082P02LogK)) = N3.frac (995184922381) 1099511627776 := root129_rdn_cert (995184922381 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082P02LogDown = N3.frac (995184922381) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (995184922381 : Int) * 1099511627776 = (995184922381 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G032082P02LogArgument / pow2z q11EdgeS001G032082P02LogK)) = q11EdgeS001G032082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082P02LogUp_exact : rup (q11EdgeS001G032082P02LogArgument / pow2z q11EdgeS001G032082P02LogK) = q11EdgeS001G032082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G032082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G032082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P02LogArgument = N3.frac (91073310767302434509879009978341806567982841) (25155165114707730163477834798061346025000000) := rfl
  have hInt10 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100620660458830920653911339192245384100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91073310767302434509879009978341806567982841 : Int) * 1 * (100620660458830920653911339192245384100000000 : Int) = (91073310767302434509879009978341806567982841 : Int) * 25155165114707730163477834798061346025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P02LogArgument / pow2z q11EdgeS001G032082P02LogK) = N3.frac (91073310767302434509879009978341806567982841) (100620660458830920653911339192245384100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100620660458830920653911339192245384100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((995184922382 : Int)-1) * 100620660458830920653911339192245384100000000 < (91073310767302434509879009978341806567982841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59601707479181156011460432211309970646991615 rfl
  have hInt18 : (91073310767302434509879009978341806567982841 : Int) * 1099511627776 ≤ (995184922382 : Int) * 100620660458830920653911339192245384100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41018952979649764642450906980935413453008384 rfl
  have hBridge19 : (rup (q11EdgeS001G032082P02LogArgument / pow2z q11EdgeS001G032082P02LogK)) = N3.frac (995184922382) 1099511627776 := root129_rup_cert (995184922382 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082P02LogUp = N3.frac (497592461191) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (995184922382 : Int) * 549755813888 = (497592461191 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G032082P02LogArgument / pow2z q11EdgeS001G032082P02LogK)) = q11EdgeS001G032082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082P02LogY_exact : logCoordinate q11EdgeS001G032082P02LogDown = q11EdgeS001G032082P02LogY := by
  have hBridge1 : q11EdgeS001G032082P02LogDown = N3.frac (995184922381) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((995184922381 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-104326705395 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G032082P02LogDown - (1 : Rat)) = N3.frac (-104326705395) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((995184922381 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2094696550157 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G032082P02LogDown + (1 : Rat)) = N3.frac (2094696550157) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-104326705395 : Int) * 1099511627776 * (2094696550157 : Int) = (-104326705395 : Int) * 1099511627776 * (2094696550157 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G032082P02LogDown - (1 : Rat)) / (q11EdgeS001G032082P02LogDown + (1 : Rat))) = N3.frac (-104326705395) (2094696550157) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G032082P02LogDown = ((q11EdgeS001G032082P02LogDown - (1 : Rat)) / (q11EdgeS001G032082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G032082P02LogDown = N3.frac (-104326705395) (2094696550157) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G032082P02LogY = N3.frac (-104326705395) (2094696550157) := rfl
  have hInt23 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-104326705395 : Int) * 2094696550157 = (-104326705395 : Int) * 2094696550157 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G032082P02LogDown = q11EdgeS001G032082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G032082P02LogH0 : Rat := ((11393802788731730368354915817110583403008648025660323269479476868258001926447834805389389614168613700698017808367404903284468 : Rat) / 11384375566386851806799509467731513845232381795173855861727949420310906680314360220207913223862919504218286503544429194287743)
def q11EdgeS001G032082P02LogH1 : Rat := ((2598447936211686523237626147162751502125967069035435136827108480302137571311135181584109007234941127 : Rat) / 7783738450877679029160490297467191089884560838170942893448550253468114035357653097831547817898314421)
def q11EdgeS001G032082P02LogH2 : Rat := ((592372709476282331451604477598898783595807068112556403488307611449258612768 : Rat) / 2956614817209927619023650586420703678914514343347052464185734943926467600715)
def q11EdgeS001G032082P02LogH3 : Rat := ((19289601373387214955638564118305747133572726476501 : Rat) / 134766673867767661352819884251654536760796389212407)
def q11EdgeS001G032082P02LogH4 : Rat := ((4396658778433016862084124 : Rat) / 39489782735156734950521841)
def q11EdgeS001G032082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082P02LogP1 : Rat := ((10884061458575122106025 : Rat) / 4387753637239637216724649)
def q11EdgeS001G032082P02LogP2 : Rat := ((118462793834040414459991749605738631341300625 : Rat) / 19252381981109665907545697750236362394399484173201)
def q11EdgeS001G032082P02LogP3 : Rat := ((1289356328644209894913780792381000851140897841236521136012648765625 : Rat) / 84474709063140789114961445326305819397557552667058641833878141255041931449)
def q11EdgeS001G032082P02LogP4 : Rat := ((14033433522966363639239831783099708960477196005023293448938970356318357810374866625390625 : Rat) / 370654211946556144245737633212723385232598135150997280640407154927053049302745385611026086566586401)
def q11EdgeS001G032082P02LogP5 : Rat := ((152740752938794294158753119790274553452910129946099811075216251256944531454775216978576926645354390988291015625 : Rat) / 1626339366626693115257072781104501977890340256453407980246849917187272382902051460029701889123274214888326643363489884898249)
def q11EdgeS001G032082P02LogP6 : Rat := ((1662439742214875793549602946827419760416801770778920680744500082401387019755987101506993518820490461066468928079405491271836181640625 : Rat) / 7135976471302280577020230530378222015413216840223684532498417780528846954590620958618657949594258904203080336173870539733866030529499415236415239601)
theorem q11EdgeS001G032082P02LogH6_exact : hsum (q11EdgeS001G032082P02LogY ^ 2) 6 0 = q11EdgeS001G032082P02LogH6 := by
  have hBridge1 : q11EdgeS001G032082P02LogY = N3.frac (-104326705395) (2094696550157) := rfl
  have hInt2 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104326705395 : Int) * (-104326705395 : Int) * (4387753637239637216724649 : Int) = (10884061458575122106025 : Int) * 2094696550157 * 2094696550157 := rfl
  have hBridge6 : (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) = N3.frac (10884061458575122106025) (4387753637239637216724649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P02LogY ^ 2) = (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) := pow_two q11EdgeS001G032082P02LogY
  have hBridge8 : (q11EdgeS001G032082P02LogY ^ 2) = N3.frac (10884061458575122106025) (4387753637239637216724649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G032082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G032082P02LogH5_exact : hsum (q11EdgeS001G032082P02LogY ^ 2) 5 1 = q11EdgeS001G032082P02LogH5 := by
  have hBridge1 : q11EdgeS001G032082P02LogY = N3.frac (-104326705395) (2094696550157) := rfl
  have hInt2 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104326705395 : Int) * (-104326705395 : Int) * (4387753637239637216724649 : Int) = (10884061458575122106025 : Int) * 2094696550157 * 2094696550157 := rfl
  have hBridge6 : (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) = N3.frac (10884061458575122106025) (4387753637239637216724649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P02LogY ^ 2) = (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) := pow_two q11EdgeS001G032082P02LogY
  have hBridge8 : (q11EdgeS001G032082P02LogY ^ 2) = N3.frac (10884061458575122106025) (4387753637239637216724649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10884061458575122106025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4387753637239637216724649 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G032082P02LogY ^ 2) * q11EdgeS001G032082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082P02LogY ^ 2) * q11EdgeS001G032082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082P02LogY ^ 2) * q11EdgeS001G032082P02LogH6)) = q11EdgeS001G032082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P02LogY ^ 2) 5 0 q11EdgeS001G032082P02LogH6 q11EdgeS001G032082P02LogH5 q11EdgeS001G032082P02LogH6_exact hBridge32
theorem q11EdgeS001G032082P02LogH4_exact : hsum (q11EdgeS001G032082P02LogY ^ 2) 4 2 = q11EdgeS001G032082P02LogH4 := by
  have hBridge1 : q11EdgeS001G032082P02LogY = N3.frac (-104326705395) (2094696550157) := rfl
  have hInt2 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104326705395 : Int) * (-104326705395 : Int) * (4387753637239637216724649 : Int) = (10884061458575122106025 : Int) * 2094696550157 * 2094696550157 := rfl
  have hBridge6 : (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) = N3.frac (10884061458575122106025) (4387753637239637216724649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P02LogY ^ 2) = (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) := pow_two q11EdgeS001G032082P02LogY
  have hBridge8 : (q11EdgeS001G032082P02LogY ^ 2) = N3.frac (10884061458575122106025) (4387753637239637216724649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P02LogH4 = N3.frac (4396658778433016862084124) (39489782735156734950521841) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10884061458575122106025 : Int) * (1 : Int) * (4387753637239637216724649 : Int) = (989460132597738373275 : Int) * 4387753637239637216724649 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G032082P02LogY ^ 2) * q11EdgeS001G032082P02LogH5) = N3.frac (989460132597738373275) (4387753637239637216724649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39489782735156734950521841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4387753637239637216724649 + (989460132597738373275 : Int) * 9) * (39489782735156734950521841 : Int) = (4396658778433016862084124 : Int) * 9 * 4387753637239637216724649 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082P02LogY ^ 2) * q11EdgeS001G032082P02LogH5)) = N3.frac (4396658778433016862084124) (39489782735156734950521841) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39489782735156734950521841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39489782735156734950521841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4396658778433016862084124 : Int) * 39489782735156734950521841 = (4396658778433016862084124 : Int) * 39489782735156734950521841 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082P02LogY ^ 2) * q11EdgeS001G032082P02LogH5)) = q11EdgeS001G032082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P02LogY ^ 2) 4 1 q11EdgeS001G032082P02LogH5 q11EdgeS001G032082P02LogH4 q11EdgeS001G032082P02LogH5_exact hBridge32
theorem q11EdgeS001G032082P02LogH3_exact : hsum (q11EdgeS001G032082P02LogY ^ 2) 3 3 = q11EdgeS001G032082P02LogH3 := by
  have hBridge1 : q11EdgeS001G032082P02LogY = N3.frac (-104326705395) (2094696550157) := rfl
  have hInt2 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104326705395 : Int) * (-104326705395 : Int) * (4387753637239637216724649 : Int) = (10884061458575122106025 : Int) * 2094696550157 * 2094696550157 := rfl
  have hBridge6 : (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) = N3.frac (10884061458575122106025) (4387753637239637216724649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P02LogY ^ 2) = (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) := pow_two q11EdgeS001G032082P02LogY
  have hBridge8 : (q11EdgeS001G032082P02LogY ^ 2) = N3.frac (10884061458575122106025) (4387753637239637216724649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P02LogH3 = N3.frac (19289601373387214955638564118305747133572726476501) (134766673867767661352819884251654536760796389212407) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P02LogH4 = N3.frac (4396658778433016862084124) (39489782735156734950521841) := rfl
  have hInt19 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39489782735156734950521841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19252381981109665907545697750236362394399484173201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10884061458575122106025 : Int) * (4396658778433016862084124 : Int) * (19252381981109665907545697750236362394399484173201 : Int) = (5317056039649864013266624009912105596177471900 : Int) * 4387753637239637216724649 * 39489782735156734950521841 := rfl
  have hBridge23 : ((q11EdgeS001G032082P02LogY ^ 2) * q11EdgeS001G032082P02LogH4) = N3.frac (5317056039649864013266624009912105596177471900) (19252381981109665907545697750236362394399484173201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19252381981109665907545697750236362394399484173201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (134766673867767661352819884251654536760796389212407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19252381981109665907545697750236362394399484173201 + (5317056039649864013266624009912105596177471900 : Int) * 7) * (134766673867767661352819884251654536760796389212407 : Int) = (19289601373387214955638564118305747133572726476501 : Int) * 7 * 19252381981109665907545697750236362394399484173201 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082P02LogY ^ 2) * q11EdgeS001G032082P02LogH4)) = N3.frac (19289601373387214955638564118305747133572726476501) (134766673867767661352819884251654536760796389212407) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (134766673867767661352819884251654536760796389212407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (134766673867767661352819884251654536760796389212407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19289601373387214955638564118305747133572726476501 : Int) * 134766673867767661352819884251654536760796389212407 = (19289601373387214955638564118305747133572726476501 : Int) * 134766673867767661352819884251654536760796389212407 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082P02LogY ^ 2) * q11EdgeS001G032082P02LogH4)) = q11EdgeS001G032082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P02LogY ^ 2) 3 2 q11EdgeS001G032082P02LogH4 q11EdgeS001G032082P02LogH3 q11EdgeS001G032082P02LogH4_exact hBridge32
theorem q11EdgeS001G032082P02LogH2_exact : hsum (q11EdgeS001G032082P02LogY ^ 2) 2 4 = q11EdgeS001G032082P02LogH2 := by
  have hBridge1 : q11EdgeS001G032082P02LogY = N3.frac (-104326705395) (2094696550157) := rfl
  have hInt2 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104326705395 : Int) * (-104326705395 : Int) * (4387753637239637216724649 : Int) = (10884061458575122106025 : Int) * 2094696550157 * 2094696550157 := rfl
  have hBridge6 : (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) = N3.frac (10884061458575122106025) (4387753637239637216724649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P02LogY ^ 2) = (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) := pow_two q11EdgeS001G032082P02LogY
  have hBridge8 : (q11EdgeS001G032082P02LogY ^ 2) = N3.frac (10884061458575122106025) (4387753637239637216724649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P02LogH2 = N3.frac (592372709476282331451604477598898783595807068112556403488307611449258612768) (2956614817209927619023650586420703678914514343347052464185734943926467600715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P02LogH3 = N3.frac (19289601373387214955638564118305747133572726476501) (134766673867767661352819884251654536760796389212407) := rfl
  have hInt19 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (134766673867767661352819884251654536760796389212407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (591322963441985523804730117284140735782902868669410492837146988785293520143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10884061458575122106025 : Int) * (19289601373387214955638564118305747133572726476501 : Int) * (591322963441985523804730117284140735782902868669410492837146988785293520143 : Int) = (209949206859361529374872062951609562580839888629182130232124532793018525 : Int) * 4387753637239637216724649 * 134766673867767661352819884251654536760796389212407 := rfl
  have hBridge23 : ((q11EdgeS001G032082P02LogY ^ 2) * q11EdgeS001G032082P02LogH3) = N3.frac (209949206859361529374872062951609562580839888629182130232124532793018525) (591322963441985523804730117284140735782902868669410492837146988785293520143) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (591322963441985523804730117284140735782902868669410492837146988785293520143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2956614817209927619023650586420703678914514343347052464185734943926467600715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 591322963441985523804730117284140735782902868669410492837146988785293520143 + (209949206859361529374872062951609562580839888629182130232124532793018525 : Int) * 5) * (2956614817209927619023650586420703678914514343347052464185734943926467600715 : Int) = (592372709476282331451604477598898783595807068112556403488307611449258612768 : Int) * 5 * 591322963441985523804730117284140735782902868669410492837146988785293520143 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082P02LogY ^ 2) * q11EdgeS001G032082P02LogH3)) = N3.frac (592372709476282331451604477598898783595807068112556403488307611449258612768) (2956614817209927619023650586420703678914514343347052464185734943926467600715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2956614817209927619023650586420703678914514343347052464185734943926467600715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2956614817209927619023650586420703678914514343347052464185734943926467600715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (592372709476282331451604477598898783595807068112556403488307611449258612768 : Int) * 2956614817209927619023650586420703678914514343347052464185734943926467600715 = (592372709476282331451604477598898783595807068112556403488307611449258612768 : Int) * 2956614817209927619023650586420703678914514343347052464185734943926467600715 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082P02LogY ^ 2) * q11EdgeS001G032082P02LogH3)) = q11EdgeS001G032082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P02LogY ^ 2) 2 3 q11EdgeS001G032082P02LogH3 q11EdgeS001G032082P02LogH2 q11EdgeS001G032082P02LogH3_exact hBridge32
theorem q11EdgeS001G032082P02LogH1_exact : hsum (q11EdgeS001G032082P02LogY ^ 2) 1 5 = q11EdgeS001G032082P02LogH1 := by
  have hBridge1 : q11EdgeS001G032082P02LogY = N3.frac (-104326705395) (2094696550157) := rfl
  have hInt2 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104326705395 : Int) * (-104326705395 : Int) * (4387753637239637216724649 : Int) = (10884061458575122106025 : Int) * 2094696550157 * 2094696550157 := rfl
  have hBridge6 : (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) = N3.frac (10884061458575122106025) (4387753637239637216724649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P02LogY ^ 2) = (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) := pow_two q11EdgeS001G032082P02LogY
  have hBridge8 : (q11EdgeS001G032082P02LogY ^ 2) = N3.frac (10884061458575122106025) (4387753637239637216724649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P02LogH1 = N3.frac (2598447936211686523237626147162751502125967069035435136827108480302137571311135181584109007234941127) (7783738450877679029160490297467191089884560838170942893448550253468114035357653097831547817898314421) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P02LogH2 = N3.frac (592372709476282331451604477598898783595807068112556403488307611449258612768) (2956614817209927619023650586420703678914514343347052464185734943926467600715) := rfl
  have hInt19 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2956614817209927619023650586420703678914514343347052464185734943926467600715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2594579483625893009720163432489063696628186946056980964482850084489371345119217699277182605966104807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10884061458575122106025 : Int) * (592372709476282331451604477598898783595807068112556403488307611449258612768 : Int) * (2594579483625893009720163432489063696628186946056980964482850084489371345119217699277182605966104807 : Int) = (1289484195264504505820904891229268499260040992818057448086131937588742063972494102308800422945440 : Int) * 4387753637239637216724649 * 2956614817209927619023650586420703678914514343347052464185734943926467600715 := rfl
  have hBridge23 : ((q11EdgeS001G032082P02LogY ^ 2) * q11EdgeS001G032082P02LogH2) = N3.frac (1289484195264504505820904891229268499260040992818057448086131937588742063972494102308800422945440) (2594579483625893009720163432489063696628186946056980964482850084489371345119217699277182605966104807) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2594579483625893009720163432489063696628186946056980964482850084489371345119217699277182605966104807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7783738450877679029160490297467191089884560838170942893448550253468114035357653097831547817898314421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2594579483625893009720163432489063696628186946056980964482850084489371345119217699277182605966104807 + (1289484195264504505820904891229268499260040992818057448086131937588742063972494102308800422945440 : Int) * 3) * (7783738450877679029160490297467191089884560838170942893448550253468114035357653097831547817898314421 : Int) = (2598447936211686523237626147162751502125967069035435136827108480302137571311135181584109007234941127 : Int) * 3 * 2594579483625893009720163432489063696628186946056980964482850084489371345119217699277182605966104807 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082P02LogY ^ 2) * q11EdgeS001G032082P02LogH2)) = N3.frac (2598447936211686523237626147162751502125967069035435136827108480302137571311135181584109007234941127) (7783738450877679029160490297467191089884560838170942893448550253468114035357653097831547817898314421) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7783738450877679029160490297467191089884560838170942893448550253468114035357653097831547817898314421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7783738450877679029160490297467191089884560838170942893448550253468114035357653097831547817898314421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2598447936211686523237626147162751502125967069035435136827108480302137571311135181584109007234941127 : Int) * 7783738450877679029160490297467191089884560838170942893448550253468114035357653097831547817898314421 = (2598447936211686523237626147162751502125967069035435136827108480302137571311135181584109007234941127 : Int) * 7783738450877679029160490297467191089884560838170942893448550253468114035357653097831547817898314421 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082P02LogY ^ 2) * q11EdgeS001G032082P02LogH2)) = q11EdgeS001G032082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P02LogY ^ 2) 1 4 q11EdgeS001G032082P02LogH2 q11EdgeS001G032082P02LogH1 q11EdgeS001G032082P02LogH2_exact hBridge32
theorem q11EdgeS001G032082P02LogH0_exact : hsum (q11EdgeS001G032082P02LogY ^ 2) 0 6 = q11EdgeS001G032082P02LogH0 := by
  have hBridge1 : q11EdgeS001G032082P02LogY = N3.frac (-104326705395) (2094696550157) := rfl
  have hInt2 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104326705395 : Int) * (-104326705395 : Int) * (4387753637239637216724649 : Int) = (10884061458575122106025 : Int) * 2094696550157 * 2094696550157 := rfl
  have hBridge6 : (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) = N3.frac (10884061458575122106025) (4387753637239637216724649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P02LogY ^ 2) = (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) := pow_two q11EdgeS001G032082P02LogY
  have hBridge8 : (q11EdgeS001G032082P02LogY ^ 2) = N3.frac (10884061458575122106025) (4387753637239637216724649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P02LogH0 = N3.frac (11393802788731730368354915817110583403008648025660323269479476868258001926447834805389389614168613700698017808367404903284468) (11384375566386851806799509467731513845232381795173855861727949420310906680314360220207913223862919504218286503544429194287743) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P02LogH1 = N3.frac (2598447936211686523237626147162751502125967069035435136827108480302137571311135181584109007234941127) (7783738450877679029160490297467191089884560838170942893448550253468114035357653097831547817898314421) := rfl
  have hInt19 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7783738450877679029160490297467191089884560838170942893448550253468114035357653097831547817898314421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11384375566386851806799509467731513845232381795173855861727949420310906680314360220207913223862919504218286503544429194287743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10884061458575122106025 : Int) * (2598447936211686523237626147162751502125967069035435136827108480302137571311135181584109007234941127 : Int) * (11384375566386851806799509467731513845232381795173855861727949420310906680314360220207913223862919504218286503544429194287743 : Int) = (9427222344878561555406349379069557776266230486467407751527447947095246133474585181476390305694196479731304822975708996725 : Int) * 4387753637239637216724649 * 7783738450877679029160490297467191089884560838170942893448550253468114035357653097831547817898314421 := rfl
  have hBridge23 : ((q11EdgeS001G032082P02LogY ^ 2) * q11EdgeS001G032082P02LogH1) = N3.frac (9427222344878561555406349379069557776266230486467407751527447947095246133474585181476390305694196479731304822975708996725) (11384375566386851806799509467731513845232381795173855861727949420310906680314360220207913223862919504218286503544429194287743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11384375566386851806799509467731513845232381795173855861727949420310906680314360220207913223862919504218286503544429194287743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11384375566386851806799509467731513845232381795173855861727949420310906680314360220207913223862919504218286503544429194287743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11384375566386851806799509467731513845232381795173855861727949420310906680314360220207913223862919504218286503544429194287743 + (9427222344878561555406349379069557776266230486467407751527447947095246133474585181476390305694196479731304822975708996725 : Int) * 1) * (11384375566386851806799509467731513845232381795173855861727949420310906680314360220207913223862919504218286503544429194287743 : Int) = (11393802788731730368354915817110583403008648025660323269479476868258001926447834805389389614168613700698017808367404903284468 : Int) * 1 * 11384375566386851806799509467731513845232381795173855861727949420310906680314360220207913223862919504218286503544429194287743 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082P02LogY ^ 2) * q11EdgeS001G032082P02LogH1)) = N3.frac (11393802788731730368354915817110583403008648025660323269479476868258001926447834805389389614168613700698017808367404903284468) (11384375566386851806799509467731513845232381795173855861727949420310906680314360220207913223862919504218286503544429194287743) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11384375566386851806799509467731513845232381795173855861727949420310906680314360220207913223862919504218286503544429194287743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11384375566386851806799509467731513845232381795173855861727949420310906680314360220207913223862919504218286503544429194287743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11393802788731730368354915817110583403008648025660323269479476868258001926447834805389389614168613700698017808367404903284468 : Int) * 11384375566386851806799509467731513845232381795173855861727949420310906680314360220207913223862919504218286503544429194287743 = (11393802788731730368354915817110583403008648025660323269479476868258001926447834805389389614168613700698017808367404903284468 : Int) * 11384375566386851806799509467731513845232381795173855861727949420310906680314360220207913223862919504218286503544429194287743 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082P02LogY ^ 2) * q11EdgeS001G032082P02LogH1)) = q11EdgeS001G032082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P02LogY ^ 2) 0 5 q11EdgeS001G032082P02LogH1 q11EdgeS001G032082P02LogH0 q11EdgeS001G032082P02LogH1_exact hBridge32
theorem q11EdgeS001G032082P02LogP0_exact : (q11EdgeS001G032082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G032082P02LogP0 := by
  have hBridge1 : q11EdgeS001G032082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G032082P02LogP1_exact : (q11EdgeS001G032082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G032082P02LogP1 := by
  have hBridge1 : q11EdgeS001G032082P02LogP1 = N3.frac (10884061458575122106025) (4387753637239637216724649) := rfl
  have hBridge2 : q11EdgeS001G032082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082P02LogY = N3.frac (-104326705395) (2094696550157) := rfl
  have hInt4 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104326705395 : Int) * (-104326705395 : Int) * (4387753637239637216724649 : Int) = (10884061458575122106025 : Int) * 2094696550157 * 2094696550157 := rfl
  have hBridge8 : (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) = N3.frac (10884061458575122106025) (4387753637239637216724649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P02LogY ^ 2) = (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) := pow_two q11EdgeS001G032082P02LogY
  have hBridge10 : (q11EdgeS001G032082P02LogY ^ 2) = N3.frac (10884061458575122106025) (4387753637239637216724649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10884061458575122106025 : Int) * (4387753637239637216724649 : Int) = (10884061458575122106025 : Int) * 1 * 4387753637239637216724649 := rfl
  have hBridge15 : (q11EdgeS001G032082P02LogP0 * (q11EdgeS001G032082P02LogY ^ 2)) = N3.frac (10884061458575122106025) (4387753637239637216724649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10884061458575122106025 : Int) * 4387753637239637216724649 = (10884061458575122106025 : Int) * 4387753637239637216724649 := rfl
  have hBridge19 : (q11EdgeS001G032082P02LogP0 * (q11EdgeS001G032082P02LogY ^ 2)) = q11EdgeS001G032082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P02LogY ^ 2) 0 q11EdgeS001G032082P02LogP0 q11EdgeS001G032082P02LogP1 q11EdgeS001G032082P02LogP0_exact hBridge19
theorem q11EdgeS001G032082P02LogP2_exact : (q11EdgeS001G032082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G032082P02LogP2 := by
  have hBridge1 : q11EdgeS001G032082P02LogP2 = N3.frac (118462793834040414459991749605738631341300625) (19252381981109665907545697750236362394399484173201) := rfl
  have hBridge2 : q11EdgeS001G032082P02LogP1 = N3.frac (10884061458575122106025) (4387753637239637216724649) := rfl
  have hBridge3 : q11EdgeS001G032082P02LogY = N3.frac (-104326705395) (2094696550157) := rfl
  have hInt4 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104326705395 : Int) * (-104326705395 : Int) * (4387753637239637216724649 : Int) = (10884061458575122106025 : Int) * 2094696550157 * 2094696550157 := rfl
  have hBridge8 : (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) = N3.frac (10884061458575122106025) (4387753637239637216724649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P02LogY ^ 2) = (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) := pow_two q11EdgeS001G032082P02LogY
  have hBridge10 : (q11EdgeS001G032082P02LogY ^ 2) = N3.frac (10884061458575122106025) (4387753637239637216724649) := hBridge9.trans hBridge8
  have hInt11 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19252381981109665907545697750236362394399484173201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10884061458575122106025 : Int) * (10884061458575122106025 : Int) * (19252381981109665907545697750236362394399484173201 : Int) = (118462793834040414459991749605738631341300625 : Int) * 4387753637239637216724649 * 4387753637239637216724649 := rfl
  have hBridge15 : (q11EdgeS001G032082P02LogP1 * (q11EdgeS001G032082P02LogY ^ 2)) = N3.frac (118462793834040414459991749605738631341300625) (19252381981109665907545697750236362394399484173201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19252381981109665907545697750236362394399484173201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19252381981109665907545697750236362394399484173201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (118462793834040414459991749605738631341300625 : Int) * 19252381981109665907545697750236362394399484173201 = (118462793834040414459991749605738631341300625 : Int) * 19252381981109665907545697750236362394399484173201 := rfl
  have hBridge19 : (q11EdgeS001G032082P02LogP1 * (q11EdgeS001G032082P02LogY ^ 2)) = q11EdgeS001G032082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P02LogY ^ 2) 1 q11EdgeS001G032082P02LogP1 q11EdgeS001G032082P02LogP2 q11EdgeS001G032082P02LogP1_exact hBridge19
theorem q11EdgeS001G032082P02LogP3_exact : (q11EdgeS001G032082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G032082P02LogP3 := by
  have hBridge1 : q11EdgeS001G032082P02LogP3 = N3.frac (1289356328644209894913780792381000851140897841236521136012648765625) (84474709063140789114961445326305819397557552667058641833878141255041931449) := rfl
  have hBridge2 : q11EdgeS001G032082P02LogP2 = N3.frac (118462793834040414459991749605738631341300625) (19252381981109665907545697750236362394399484173201) := rfl
  have hBridge3 : q11EdgeS001G032082P02LogY = N3.frac (-104326705395) (2094696550157) := rfl
  have hInt4 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104326705395 : Int) * (-104326705395 : Int) * (4387753637239637216724649 : Int) = (10884061458575122106025 : Int) * 2094696550157 * 2094696550157 := rfl
  have hBridge8 : (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) = N3.frac (10884061458575122106025) (4387753637239637216724649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P02LogY ^ 2) = (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) := pow_two q11EdgeS001G032082P02LogY
  have hBridge10 : (q11EdgeS001G032082P02LogY ^ 2) = N3.frac (10884061458575122106025) (4387753637239637216724649) := hBridge9.trans hBridge8
  have hInt11 : (19252381981109665907545697750236362394399484173201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84474709063140789114961445326305819397557552667058641833878141255041931449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118462793834040414459991749605738631341300625 : Int) * (10884061458575122106025 : Int) * (84474709063140789114961445326305819397557552667058641833878141255041931449 : Int) = (1289356328644209894913780792381000851140897841236521136012648765625 : Int) * 19252381981109665907545697750236362394399484173201 * 4387753637239637216724649 := rfl
  have hBridge15 : (q11EdgeS001G032082P02LogP2 * (q11EdgeS001G032082P02LogY ^ 2)) = N3.frac (1289356328644209894913780792381000851140897841236521136012648765625) (84474709063140789114961445326305819397557552667058641833878141255041931449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84474709063140789114961445326305819397557552667058641833878141255041931449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84474709063140789114961445326305819397557552667058641833878141255041931449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1289356328644209894913780792381000851140897841236521136012648765625 : Int) * 84474709063140789114961445326305819397557552667058641833878141255041931449 = (1289356328644209894913780792381000851140897841236521136012648765625 : Int) * 84474709063140789114961445326305819397557552667058641833878141255041931449 := rfl
  have hBridge19 : (q11EdgeS001G032082P02LogP2 * (q11EdgeS001G032082P02LogY ^ 2)) = q11EdgeS001G032082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P02LogY ^ 2) 2 q11EdgeS001G032082P02LogP2 q11EdgeS001G032082P02LogP3 q11EdgeS001G032082P02LogP2_exact hBridge19
theorem q11EdgeS001G032082P02LogP4_exact : (q11EdgeS001G032082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G032082P02LogP4 := by
  have hBridge1 : q11EdgeS001G032082P02LogP4 = N3.frac (14033433522966363639239831783099708960477196005023293448938970356318357810374866625390625) (370654211946556144245737633212723385232598135150997280640407154927053049302745385611026086566586401) := rfl
  have hBridge2 : q11EdgeS001G032082P02LogP3 = N3.frac (1289356328644209894913780792381000851140897841236521136012648765625) (84474709063140789114961445326305819397557552667058641833878141255041931449) := rfl
  have hBridge3 : q11EdgeS001G032082P02LogY = N3.frac (-104326705395) (2094696550157) := rfl
  have hInt4 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104326705395 : Int) * (-104326705395 : Int) * (4387753637239637216724649 : Int) = (10884061458575122106025 : Int) * 2094696550157 * 2094696550157 := rfl
  have hBridge8 : (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) = N3.frac (10884061458575122106025) (4387753637239637216724649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P02LogY ^ 2) = (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) := pow_two q11EdgeS001G032082P02LogY
  have hBridge10 : (q11EdgeS001G032082P02LogY ^ 2) = N3.frac (10884061458575122106025) (4387753637239637216724649) := hBridge9.trans hBridge8
  have hInt11 : (84474709063140789114961445326305819397557552667058641833878141255041931449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (370654211946556144245737633212723385232598135150997280640407154927053049302745385611026086566586401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1289356328644209894913780792381000851140897841236521136012648765625 : Int) * (10884061458575122106025 : Int) * (370654211946556144245737633212723385232598135150997280640407154927053049302745385611026086566586401 : Int) = (14033433522966363639239831783099708960477196005023293448938970356318357810374866625390625 : Int) * 84474709063140789114961445326305819397557552667058641833878141255041931449 * 4387753637239637216724649 := rfl
  have hBridge15 : (q11EdgeS001G032082P02LogP3 * (q11EdgeS001G032082P02LogY ^ 2)) = N3.frac (14033433522966363639239831783099708960477196005023293448938970356318357810374866625390625) (370654211946556144245737633212723385232598135150997280640407154927053049302745385611026086566586401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (370654211946556144245737633212723385232598135150997280640407154927053049302745385611026086566586401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (370654211946556144245737633212723385232598135150997280640407154927053049302745385611026086566586401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14033433522966363639239831783099708960477196005023293448938970356318357810374866625390625 : Int) * 370654211946556144245737633212723385232598135150997280640407154927053049302745385611026086566586401 = (14033433522966363639239831783099708960477196005023293448938970356318357810374866625390625 : Int) * 370654211946556144245737633212723385232598135150997280640407154927053049302745385611026086566586401 := rfl
  have hBridge19 : (q11EdgeS001G032082P02LogP3 * (q11EdgeS001G032082P02LogY ^ 2)) = q11EdgeS001G032082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P02LogY ^ 2) 3 q11EdgeS001G032082P02LogP3 q11EdgeS001G032082P02LogP4 q11EdgeS001G032082P02LogP3_exact hBridge19
theorem q11EdgeS001G032082P02LogP5_exact : (q11EdgeS001G032082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G032082P02LogP5 := by
  have hBridge1 : q11EdgeS001G032082P02LogP5 = N3.frac (152740752938794294158753119790274553452910129946099811075216251256944531454775216978576926645354390988291015625) (1626339366626693115257072781104501977890340256453407980246849917187272382902051460029701889123274214888326643363489884898249) := rfl
  have hBridge2 : q11EdgeS001G032082P02LogP4 = N3.frac (14033433522966363639239831783099708960477196005023293448938970356318357810374866625390625) (370654211946556144245737633212723385232598135150997280640407154927053049302745385611026086566586401) := rfl
  have hBridge3 : q11EdgeS001G032082P02LogY = N3.frac (-104326705395) (2094696550157) := rfl
  have hInt4 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104326705395 : Int) * (-104326705395 : Int) * (4387753637239637216724649 : Int) = (10884061458575122106025 : Int) * 2094696550157 * 2094696550157 := rfl
  have hBridge8 : (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) = N3.frac (10884061458575122106025) (4387753637239637216724649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P02LogY ^ 2) = (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) := pow_two q11EdgeS001G032082P02LogY
  have hBridge10 : (q11EdgeS001G032082P02LogY ^ 2) = N3.frac (10884061458575122106025) (4387753637239637216724649) := hBridge9.trans hBridge8
  have hInt11 : (370654211946556144245737633212723385232598135150997280640407154927053049302745385611026086566586401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1626339366626693115257072781104501977890340256453407980246849917187272382902051460029701889123274214888326643363489884898249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14033433522966363639239831783099708960477196005023293448938970356318357810374866625390625 : Int) * (10884061458575122106025 : Int) * (1626339366626693115257072781104501977890340256453407980246849917187272382902051460029701889123274214888326643363489884898249 : Int) = (152740752938794294158753119790274553452910129946099811075216251256944531454775216978576926645354390988291015625 : Int) * 370654211946556144245737633212723385232598135150997280640407154927053049302745385611026086566586401 * 4387753637239637216724649 := rfl
  have hBridge15 : (q11EdgeS001G032082P02LogP4 * (q11EdgeS001G032082P02LogY ^ 2)) = N3.frac (152740752938794294158753119790274553452910129946099811075216251256944531454775216978576926645354390988291015625) (1626339366626693115257072781104501977890340256453407980246849917187272382902051460029701889123274214888326643363489884898249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1626339366626693115257072781104501977890340256453407980246849917187272382902051460029701889123274214888326643363489884898249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1626339366626693115257072781104501977890340256453407980246849917187272382902051460029701889123274214888326643363489884898249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (152740752938794294158753119790274553452910129946099811075216251256944531454775216978576926645354390988291015625 : Int) * 1626339366626693115257072781104501977890340256453407980246849917187272382902051460029701889123274214888326643363489884898249 = (152740752938794294158753119790274553452910129946099811075216251256944531454775216978576926645354390988291015625 : Int) * 1626339366626693115257072781104501977890340256453407980246849917187272382902051460029701889123274214888326643363489884898249 := rfl
  have hBridge19 : (q11EdgeS001G032082P02LogP4 * (q11EdgeS001G032082P02LogY ^ 2)) = q11EdgeS001G032082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P02LogY ^ 2) 4 q11EdgeS001G032082P02LogP4 q11EdgeS001G032082P02LogP5 q11EdgeS001G032082P02LogP4_exact hBridge19
theorem q11EdgeS001G032082P02LogP6_exact : (q11EdgeS001G032082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G032082P02LogP6 := by
  have hBridge1 : q11EdgeS001G032082P02LogP6 = N3.frac (1662439742214875793549602946827419760416801770778920680744500082401387019755987101506993518820490461066468928079405491271836181640625) (7135976471302280577020230530378222015413216840223684532498417780528846954590620958618657949594258904203080336173870539733866030529499415236415239601) := rfl
  have hBridge2 : q11EdgeS001G032082P02LogP5 = N3.frac (152740752938794294158753119790274553452910129946099811075216251256944531454775216978576926645354390988291015625) (1626339366626693115257072781104501977890340256453407980246849917187272382902051460029701889123274214888326643363489884898249) := rfl
  have hBridge3 : q11EdgeS001G032082P02LogY = N3.frac (-104326705395) (2094696550157) := rfl
  have hInt4 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104326705395 : Int) * (-104326705395 : Int) * (4387753637239637216724649 : Int) = (10884061458575122106025 : Int) * 2094696550157 * 2094696550157 := rfl
  have hBridge8 : (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) = N3.frac (10884061458575122106025) (4387753637239637216724649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P02LogY ^ 2) = (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) := pow_two q11EdgeS001G032082P02LogY
  have hBridge10 : (q11EdgeS001G032082P02LogY ^ 2) = N3.frac (10884061458575122106025) (4387753637239637216724649) := hBridge9.trans hBridge8
  have hInt11 : (1626339366626693115257072781104501977890340256453407980246849917187272382902051460029701889123274214888326643363489884898249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7135976471302280577020230530378222015413216840223684532498417780528846954590620958618657949594258904203080336173870539733866030529499415236415239601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (152740752938794294158753119790274553452910129946099811075216251256944531454775216978576926645354390988291015625 : Int) * (10884061458575122106025 : Int) * (7135976471302280577020230530378222015413216840223684532498417780528846954590620958618657949594258904203080336173870539733866030529499415236415239601 : Int) = (1662439742214875793549602946827419760416801770778920680744500082401387019755987101506993518820490461066468928079405491271836181640625 : Int) * 1626339366626693115257072781104501977890340256453407980246849917187272382902051460029701889123274214888326643363489884898249 * 4387753637239637216724649 := rfl
  have hBridge15 : (q11EdgeS001G032082P02LogP5 * (q11EdgeS001G032082P02LogY ^ 2)) = N3.frac (1662439742214875793549602946827419760416801770778920680744500082401387019755987101506993518820490461066468928079405491271836181640625) (7135976471302280577020230530378222015413216840223684532498417780528846954590620958618657949594258904203080336173870539733866030529499415236415239601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7135976471302280577020230530378222015413216840223684532498417780528846954590620958618657949594258904203080336173870539733866030529499415236415239601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7135976471302280577020230530378222015413216840223684532498417780528846954590620958618657949594258904203080336173870539733866030529499415236415239601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1662439742214875793549602946827419760416801770778920680744500082401387019755987101506993518820490461066468928079405491271836181640625 : Int) * 7135976471302280577020230530378222015413216840223684532498417780528846954590620958618657949594258904203080336173870539733866030529499415236415239601 = (1662439742214875793549602946827419760416801770778920680744500082401387019755987101506993518820490461066468928079405491271836181640625 : Int) * 7135976471302280577020230530378222015413216840223684532498417780528846954590620958618657949594258904203080336173870539733866030529499415236415239601 := rfl
  have hBridge19 : (q11EdgeS001G032082P02LogP5 * (q11EdgeS001G032082P02LogY ^ 2)) = q11EdgeS001G032082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P02LogY ^ 2) 5 q11EdgeS001G032082P02LogP5 q11EdgeS001G032082P02LogP6 q11EdgeS001G032082P02LogP5_exact hBridge19
def q11EdgeS001G032082P02LogPositive : QI := ⟨((707316680729 : Rat) / 549755813888), ((353658340365 : Rat) / 274877906944)⟩
theorem q11EdgeS001G032082P02LogPositive_exact : logPos q11EdgeS001G032082P02LogArgument q11EdgeS001G032082P02LogK = q11EdgeS001G032082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G032082P02LogArgument q11EdgeS001G032082P02LogK q11EdgeS001G032082P02LogDown q11EdgeS001G032082P02LogUp q11EdgeS001G032082P02LogY q11EdgeS001G032082P02LogH0 q11EdgeS001G032082P02LogP6 q11EdgeS001G032082P02LogPositive
    q11EdgeS001G032082P02LogDown_exact q11EdgeS001G032082P02LogUp_exact q11EdgeS001G032082P02LogY_exact q11EdgeS001G032082P02LogH0_exact q11EdgeS001G032082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P02LogDown = N3.frac (995184922381) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G032082P02LogUp = N3.frac (497592461191) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G032082P02LogY = N3.frac (-104326705395) (2094696550157) := rfl
  have hBridge7 : q11EdgeS001G032082P02LogH0 = N3.frac (11393802788731730368354915817110583403008648025660323269479476868258001926447834805389389614168613700698017808367404903284468) (11384375566386851806799509467731513845232381795173855861727949420310906680314360220207913223862919504218286503544429194287743) := rfl
  have hBridge8 : q11EdgeS001G032082P02LogP6 = N3.frac (1662439742214875793549602946827419760416801770778920680744500082401387019755987101506993518820490461066468928079405491271836181640625) (7135976471302280577020230530378222015413216840223684532498417780528846954590620958618657949594258904203080336173870539733866030529499415236415239601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (995184922381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 995184922380 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G032082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2094696550157 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2094696550156 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-104326705395 : Int) * 1 < (0 : Int) * 2094696550157 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104326705394 rfl
  have hBridge16 : q11EdgeS001G032082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G032082P02LogY) = N3.frac (104326705395) (2094696550157) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-104326705395) (2094696550157))
  have hInt18 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11384375566386851806799509467731513845232381795173855861727949420310906680314360220207913223862919504218286503544429194287743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23846812224602181408986934757417061364319351768334966465601108059591044209615255617536110667297677534560233548048349586050290352889825651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-104326705395 : Int) * (11393802788731730368354915817110583403008648025660323269479476868258001926447834805389389614168613700698017808367404903284468 : Int) * (23846812224602181408986934757417061364319351768334966465601108059591044209615255617536110667297677534560233548048349586050290352889825651 : Int) = (-1188677906868744659827938133251721534822259779210312946075448578233469793831865720577486008536241679408282809754009817265637160915304860 : Int) * 2094696550157 * 11384375566386851806799509467731513845232381795173855861727949420310906680314360220207913223862919504218286503544429194287743 := rfl
  have hBridge22 : (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogH0) = N3.frac (-1188677906868744659827938133251721534822259779210312946075448578233469793831865720577486008536241679408282809754009817265637160915304860) (23846812224602181408986934757417061364319351768334966465601108059591044209615255617536110667297677534560233548048349586050290352889825651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23846812224602181408986934757417061364319351768334966465601108059591044209615255617536110667297677534560233548048349586050290352889825651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23846812224602181408986934757417061364319351768334966465601108059591044209615255617536110667297677534560233548048349586050290352889825651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1188677906868744659827938133251721534822259779210312946075448578233469793831865720577486008536241679408282809754009817265637160915304860 : Int) * (23846812224602181408986934757417061364319351768334966465601108059591044209615255617536110667297677534560233548048349586050290352889825651 : Int) = (-2377355813737489319655876266503443069644519558420625892150897156466939587663731441154972017072483358816565619508019634531274321830609720 : Int) * 1 * 23846812224602181408986934757417061364319351768334966465601108059591044209615255617536110667297677534560233548048349586050290352889825651 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogH0)) = N3.frac (-2377355813737489319655876266503443069644519558420625892150897156466939587663731441154972017072483358816565619508019634531274321830609720) (23846812224602181408986934757417061364319351768334966465601108059591044209615255617536110667297677534560233548048349586050290352889825651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7135976471302280577020230530378222015413216840223684532498417780528846954590620958618657949594258904203080336173870539733866030529499415236415239601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14947705296438409437810744222780108044089492996038328262427917076934684482802009356246923063148297324527271527516130432506464767050554065115867844951755269167357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (104326705395 : Int) * (1662439742214875793549602946827419760416801770778920680744500082401387019755987101506993518820490461066468928079405491271836181640625 : Int) * (14947705296438409437810744222780108044089492996038328262427917076934684482802009356246923063148297324527271527516130432506464767050554065115867844951755269167357 : Int) = (173436861222991091700166267952888071253005160748166777536104309363242727749459911126340073370159696221089221372661579854662097182723192138671875 : Int) * 2094696550157 * 7135976471302280577020230530378222015413216840223684532498417780528846954590620958618657949594258904203080336173870539733866030529499415236415239601 := rfl
  have hBridge32 : ((-q11EdgeS001G032082P02LogY) * q11EdgeS001G032082P02LogP6) = N3.frac (173436861222991091700166267952888071253005160748166777536104309363242727749459911126340073370159696221089221372661579854662097182723192138671875) (14947705296438409437810744222780108044089492996038328262427917076934684482802009356246923063148297324527271527516130432506464767050554065115867844951755269167357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2094696550157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-104326705395 : Int) * (-104326705395 : Int) * (4387753637239637216724649 : Int) = (10884061458575122106025 : Int) * 2094696550157 * 2094696550157 := rfl
  have hBridge37 : (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) = N3.frac (10884061458575122106025) (4387753637239637216724649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G032082P02LogY ^ 2) = (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogY) := pow_two q11EdgeS001G032082P02LogY
  have hBridge39 : (q11EdgeS001G032082P02LogY ^ 2) = N3.frac (10884061458575122106025) (4387753637239637216724649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4387753637239637216724649 - (10884061458575122106025 : Int) * 1) * (4387753637239637216724649 : Int) = (4376869575781062094618624 : Int) * 1 * 4387753637239637216724649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G032082P02LogY ^ 2)) = N3.frac (4376869575781062094618624) (4387753637239637216724649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14947705296438409437810744222780108044089492996038328262427917076934684482802009356246923063148297324527271527516130432506464767050554065115867844951755269167357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4387753637239637216724649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14910626700746456484821476400878892431945720978065986439753397203098279866872201773500965123376456839819373926181979111922120532118832343653338474075869813932032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4376869575781062094618624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (173436861222991091700166267952888071253005160748166777536104309363242727749459911126340073370159696221089221372661579854662097182723192138671875 : Int) * 4387753637239637216724649 * (14910626700746456484821476400878892431945720978065986439753397203098279866872201773500965123376456839819373926181979111922120532118832343653338474075869813932032 : Int) = (173436861222991091700166267952888071253005160748166777536104309363242727749459911126340073370159696221089221372661579854662097182723192138671875 : Int) * 14947705296438409437810744222780108044089492996038328262427917076934684482802009356246923063148297324527271527516130432506464767050554065115867844951755269167357 * (4376869575781062094618624 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G032082P02LogY) * q11EdgeS001G032082P02LogP6) / ((1 : Rat) - (q11EdgeS001G032082P02LogY ^ 2))) = N3.frac (173436861222991091700166267952888071253005160748166777536104309363242727749459911126340073370159696221089221372661579854662097182723192138671875) (14910626700746456484821476400878892431945720978065986439753397203098279866872201773500965123376456839819373926181979111922120532118832343653338474075869813932032) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14910626700746456484821476400878892431945720978065986439753397203098279866872201773500965123376456839819373926181979111922120532118832343653338474075869813932032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7455313350373228242410738200439446215972860489032993219876698601549139933436100886750482561688228419909686963090989555961060266059416171826669237037934906966016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (173436861222991091700166267952888071253005160748166777536104309363242727749459911126340073370159696221089221372661579854662097182723192138671875 : Int) * (7455313350373228242410738200439446215972860489032993219876698601549139933436100886750482561688228419909686963090989555961060266059416171826669237037934906966016 : Int) = (173436861222991091700166267952888071253005160748166777536104309363242727749459911126340073370159696221089221372661579854662097182723192138671875 : Int) * 1 * 14910626700746456484821476400878892431945720978065986439753397203098279866872201773500965123376456839819373926181979111922120532118832343653338474075869813932032 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G032082P02LogY) * q11EdgeS001G032082P02LogP6) / ((1 : Rat) - (q11EdgeS001G032082P02LogY ^ 2)))) = N3.frac (173436861222991091700166267952888071253005160748166777536104309363242727749459911126340073370159696221089221372661579854662097182723192138671875) (7455313350373228242410738200439446215972860489032993219876698601549139933436100886750482561688228419909686963090989555961060266059416171826669237037934906966016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G032082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G032082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G032082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G032082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((497592461191 : Int) * 1099511627776 - (995184922381 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G032082P02LogUp - q11EdgeS001G032082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (995184922381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (995184922381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (995184922381 : Int) = (1 : Int) * 1099511627776 * (995184922381 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G032082P02LogUp - q11EdgeS001G032082P02LogDown) / q11EdgeS001G032082P02LogDown) = N3.frac (1) (995184922381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (23846812224602181408986934757417061364319351768334966465601108059591044209615255617536110667297677534560233548048349586050290352889825651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7455313350373228242410738200439446215972860489032993219876698601549139933436100886750482561688228419909686963090989555961060266059416171826669237037934906966016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (52187193452612597696875167403076123511810023423230952539136890210843979534052706207253377931817598939367808741636926891727421862415913202786684659265544348762112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2377355813737489319655876266503443069644519558420625892150897156466939587663731441154972017072483358816565619508019634531274321830609720 : Int) * 7455313350373228242410738200439446215972860489032993219876698601549139933436100886750482561688228419909686963090989555961060266059416171826669237037934906966016 - (173436861222991091700166267952888071253005160748166777536104309363242727749459911126340073370159696221089221372661579854662097182723192138671875 : Int) * 23846812224602181408986934757417061364319351768334966465601108059591044209615255617536110667297677534560233548048349586050290352889825651) * (52187193452612597696875167403076123511810023423230952539136890210843979534052706207253377931817598939367808741636926891727421862415913202786684659265544348762112 : Int) = (-5202688165976924489868439079964695037801166581426216154662242103425723524491716319897311528350358586439076129679146376078766668901956460563175272696391364415765 : Int) * 23846812224602181408986934757417061364319351768334966465601108059591044209615255617536110667297677534560233548048349586050290352889825651 * 7455313350373228242410738200439446215972860489032993219876698601549139933436100886750482561688228419909686963090989555961060266059416171826669237037934906966016 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082P02LogY) * q11EdgeS001G032082P02LogP6) / ((1 : Rat) - (q11EdgeS001G032082P02LogY ^ 2))))) = N3.frac (-5202688165976924489868439079964695037801166581426216154662242103425723524491716319897311528350358586439076129679146376078766668901956460563175272696391364415765) (52187193452612597696875167403076123511810023423230952539136890210843979534052706207253377931817598939367808741636926891727421862415913202786684659265544348762112) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G032082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (52187193452612597696875167403076123511810023423230952539136890210843979534052706207253377931817598939367808741636926891727421862415913202786684659265544348762112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (24884793020540522430837234212434827571778308593383289594238705735609044806505539992930115667256164045032410021608794637550078326423603631394712762482425856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5202688165976924489868439079964695037801166581426216154662242103425723524491716319897311528350358586439076129679146376078766668901956460563175272696391364415765 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 52187193452612597696875167403076123511810023423230952539136890210843979534052706207253377931817598939367808741636926891727421862415913202786684659265544348762112) * (24884793020540522430837234212434827571778308593383289594238705735609044806505539992930115667256164045032410021608794637550078326423603631394712762482425856000000000000000000000 : Int) = (32016813201929471651608748533150384906941760519274468787506606385499854910841636283764149436898337289547247423663835486443339250196723256806316278696043837052883501032539906279 : Int) * 52187193452612597696875167403076123511810023423230952539136890210843979534052706207253377931817598939367808741636926891727421862415913202786684659265544348762112 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082P02LogY) * q11EdgeS001G032082P02LogP6) / ((1 : Rat) - (q11EdgeS001G032082P02LogY ^ 2))))) + ((q11EdgeS001G032082P02LogK : Rat) * L2.lo)) = N3.frac (32016813201929471651608748533150384906941760519274468787506606385499854910841636283764149436898337289547247423663835486443339250196723256806316278696043837052883501032539906279) (24884793020540522430837234212434827571778308593383289594238705735609044806505539992930115667256164045032410021608794637550078326423603631394712762482425856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (23846812224602181408986934757417061364319351768334966465601108059591044209615255617536110667297677534560233548048349586050290352889825651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7455313350373228242410738200439446215972860489032993219876698601549139933436100886750482561688228419909686963090989555961060266059416171826669237037934906966016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (52187193452612597696875167403076123511810023423230952539136890210843979534052706207253377931817598939367808741636926891727421862415913202786684659265544348762112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2377355813737489319655876266503443069644519558420625892150897156466939587663731441154972017072483358816565619508019634531274321830609720 : Int) * 7455313350373228242410738200439446215972860489032993219876698601549139933436100886750482561688228419909686963090989555961060266059416171826669237037934906966016 + (173436861222991091700166267952888071253005160748166777536104309363242727749459911126340073370159696221089221372661579854662097182723192138671875 : Int) * 23846812224602181408986934757417061364319351768334966465601108059591044209615255617536110667297677534560233548048349586050290352889825651) * (52187193452612597696875167403076123511810023423230952539136890210843979534052706207253377931817598939367808741636926891727421862415913202786684659265544348762112 : Int) = (-5202688165976922061752381958089411235473415240993218612589991629090838019031385234499123035911602817678048947443399280829667451639838495293814714571701423009515 : Int) * 23846812224602181408986934757417061364319351768334966465601108059591044209615255617536110667297677534560233548048349586050290352889825651 * 7455313350373228242410738200439446215972860489032993219876698601549139933436100886750482561688228419909686963090989555961060266059416171826669237037934906966016 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P02LogY) * q11EdgeS001G032082P02LogP6) / ((1 : Rat) - (q11EdgeS001G032082P02LogY ^ 2))))) = N3.frac (-5202688165976922061752381958089411235473415240993218612589991629090838019031385234499123035911602817678048947443399280829667451639838495293814714571701423009515) (52187193452612597696875167403076123511810023423230952539136890210843979534052706207253377931817598939367808741636926891727421862415913202786684659265544348762112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (52187193452612597696875167403076123511810023423230952539136890210843979534052706207253377931817598939367808741636926891727421862415913202786684659265544348762112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (995184922381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (52187193452612597696875167403076123511810023423230952539136890210843979534052706207253377931817598939367808741636926891727421862415913202786684659265544348762112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5202688165976922061752381958089411235473415240993218612589991629090838019031385234499123035911602817678048947443399280829667451639838495293814714571701423009515 : Int) * 995184922381 + (1 : Int) * 52187193452612597696875167403076123511810023423230952539136890210843979534052706207253377931817598939367808741636926891727421862415913202786684659265544348762112) * (52187193452612597696875167403076123511810023423230952539136890210843979534052706207253377931817598939367808741636926891727421862415913202786684659265544348762112 : Int) = (-5202688165924482367099700037699339895812926551333224112931793383027215123365564790843551737802163903417527853449061943060200722117221594236808071237461725245163 : Int) * 52187193452612597696875167403076123511810023423230952539136890210843979534052706207253377931817598939367808741636926891727421862415913202786684659265544348762112 * 995184922381 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P02LogY) * q11EdgeS001G032082P02LogP6) / ((1 : Rat) - (q11EdgeS001G032082P02LogY ^ 2))))) + ((q11EdgeS001G032082P02LogUp - q11EdgeS001G032082P02LogDown) / q11EdgeS001G032082P02LogDown)) = N3.frac (-5202688165924482367099700037699339895812926551333224112931793383027215123365564790843551737802163903417527853449061943060200722117221594236808071237461725245163) (52187193452612597696875167403076123511810023423230952539136890210843979534052706207253377931817598939367808741636926891727421862415913202786684659265544348762112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G032082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (52187193452612597696875167403076123511810023423230952539136890210843979534052706207253377931817598939367808741636926891727421862415913202786684659265544348762112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (24884793020540522430837234212434827571778308593383289594238705735609044806505539992930115667256164045032410021608794637550078326423603631394712762482425856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5202688165924482367099700037699339895812926551333224112931793383027215123365564790843551737802163903417527853449061943060200722117221594236808071237461725245163 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 52187193452612597696875167403076123511810023423230952539136890210843979534052706207253377931817598939367808741636926891727421862415913202786684659265544348762112) * (24884793020540522430837234212434827571778308593383289594238705735609044806505539992930115667256164045032410021608794637550078326423603631394712762482425856000000000000000000000 : Int) = (32016813201954478004449703041536319897529944096287076499658166581062680259793178808805466303590069741670915632784452223283254317997249265464640541879523844976093344343149289241 : Int) * 52187193452612597696875167403076123511810023423230952539136890210843979534052706207253377931817598939367808741636926891727421862415913202786684659265544348762112 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P02LogY) * q11EdgeS001G032082P02LogP6) / ((1 : Rat) - (q11EdgeS001G032082P02LogY ^ 2))))) + ((q11EdgeS001G032082P02LogUp - q11EdgeS001G032082P02LogDown) / q11EdgeS001G032082P02LogDown)) + ((q11EdgeS001G032082P02LogK : Rat) * L2.hi)) = N3.frac (32016813201954478004449703041536319897529944096287076499658166581062680259793178808805466303590069741670915632784452223283254317997249265464640541879523844976093344343149289241) (24884793020540522430837234212434827571778308593383289594238705735609044806505539992930115667256164045032410021608794637550078326423603631394712762482425856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (24884793020540522430837234212434827571778308593383289594238705735609044806505539992930115667256164045032410021608794637550078326423603631394712762482425856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1414633361458 : Int) * 24884793020540522430837234212434827571778308593383289594238705735609044806505539992930115667256164045032410021608794637550078326423603631394712762482425856000000000000000000000 ≤ (32016813201929471651608748533150384906941760519274468787506606385499854910841636283764149436898337289547247423663835486443339250196723256806316278696043837052883501032539906279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19783473169256317562110615817108930351191543365320674058733572895845633818680306584866663263097169429470482349716667056977127998790786748486792685935782766781729096501773205504 rfl
  have hInt115 : (32016813201929471651608748533150384906941760519274468787506606385499854910841636283764149436898337289547247423663835486443339250196723256806316278696043837052883501032539906279 : Int) * 1099511627776 < ((1414633361458 : Int)+1) * 24884793020540522430837234212434827571778308593383289594238705735609044806505539992930115667256164045032410021608794637550078326423603631394712762482425856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5101319851284204868726618395325897220586765228062615535505132839763410987825233408063452404158994615561927671892127580572950327632816882907920076546643089218270903498226794495 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082P02LogY) * q11EdgeS001G032082P02LogP6) / ((1 : Rat) - (q11EdgeS001G032082P02LogY ^ 2))))) + ((q11EdgeS001G032082P02LogK : Rat) * L2.lo))) = N3.frac (1414633361458) 1099511627776 := root129_rdn_cert (1414633361458 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (24884793020540522430837234212434827571778308593383289594238705735609044806505539992930115667256164045032410021608794637550078326423603631394712762482425856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1414633361460 : Int)-1) * 24884793020540522430837234212434827571778308593383289594238705735609044806505539992930115667256164045032410021608794637550078326423603631394712762482425856000000000000000000000 < (32016813201954478004449703041536319897529944096287076499658166581062680259793178808805466303590069741670915632784452223283254317997249265464640541879523844976093344343149289241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22393455865614688684258605530003067211655795634230590305825859059542325666438316342767292031819426050790150171992314946372805521305563542396011187455188940055756527549353558015 rfl
  have hInt119 : (32016813201954478004449703041536319897529944096287076499658166581062680259793178808805466303590069741670915632784452223283254317997249265464640541879523844976093344343149289241 : Int) * 1099511627776 ≤ (1414633361460 : Int) * 24884793020540522430837234212434827571778308593383289594238705735609044806505539992930115667256164045032410021608794637550078326423603631394712762482425856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2491337154925833746578628682431760360122512959152699288412846676066719140067223650162823635436737994242259849616479691177272805118040088998701575027236915944243472450646441984 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P02LogY) * q11EdgeS001G032082P02LogP6) / ((1 : Rat) - (q11EdgeS001G032082P02LogY ^ 2))))) + ((q11EdgeS001G032082P02LogUp - q11EdgeS001G032082P02LogDown) / q11EdgeS001G032082P02LogDown)) + ((q11EdgeS001G032082P02LogK : Rat) * L2.hi))) = N3.frac (1414633361460) 1099511627776 := root129_rup_cert (1414633361460 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G032082P02LogPositive.lo = N3.frac (707316680729) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G032082P02LogPositive.hi = N3.frac (353658340365) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1414633361458 : Int) * 549755813888 = (707316680729 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082P02LogY) * q11EdgeS001G032082P02LogP6) / ((1 : Rat) - (q11EdgeS001G032082P02LogY ^ 2))))) + ((q11EdgeS001G032082P02LogK : Rat) * L2.lo))) = q11EdgeS001G032082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1414633361460 : Int) * 274877906944 = (353658340365 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G032082P02LogY * q11EdgeS001G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P02LogY) * q11EdgeS001G032082P02LogP6) / ((1 : Rat) - (q11EdgeS001G032082P02LogY ^ 2))))) + ((q11EdgeS001G032082P02LogUp - q11EdgeS001G032082P02LogDown) / q11EdgeS001G032082P02LogDown)) + ((q11EdgeS001G032082P02LogK : Rat) * L2.hi))) = q11EdgeS001G032082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G032082P02LogValue : QI := ⟨((707316680729 : Rat) / 549755813888), ((353658340365 : Rat) / 274877906944)⟩
theorem q11EdgeS001G032082P02LogValue_exact : logI q11EdgeS001G032082P02LogArgument = q11EdgeS001G032082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G032082P02LogArgument q11EdgeS001G032082P02LogK q11EdgeS001G032082P02LogPositive q11EdgeS001G032082P02LogValue q11EdgeS001G032082P02LogK_exact q11EdgeS001G032082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P02LogArgument = N3.frac (91073310767302434509879009978341806567982841) (25155165114707730163477834798061346025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25155165114707730163477834798061346025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25155165114707730163477834798061346024999999 rfl
  have hInt7 : (0 : Int) * 25155165114707730163477834798061346025000000 < (91073310767302434509879009978341806567982841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91073310767302434509879009978341806567982840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G032082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082P02LogPositive.lo = N3.frac (707316680729) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G032082P02LogPositive.hi = N3.frac (353658340365) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G032082P02LogValue.lo = N3.frac (707316680729) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G032082P02LogValue.hi = N3.frac (353658340365) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (707316680729 : Int) * 549755813888 = (707316680729 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G032082P02LogPositive.lo = q11EdgeS001G032082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (353658340365 : Int) * 274877906944 = (353658340365 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G032082P02LogPositive.hi = q11EdgeS001G032082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G032082P02AtanMagnitude : Rat := ((9521926770202722879029 : Rat) / 637354964050000000000)
def q11EdgeS001G032082P02AtanReduced : Rat := ((637354964050000000000 : Rat) / 9521926770202722879029)
def q11EdgeS001G032082P02AtanRatio : Rat := ((637354964050000000000 : Rat) / 9521926770202722879029)
def q11EdgeS001G032082P02AtanDown : Rat := ((36798182285 : Rat) / 549755813888)
def q11EdgeS001G032082P02AtanUp : Rat := ((73596364571 : Rat) / 1099511627776)
def q11EdgeS001G032082P02AtanIndex : Nat := 0
theorem q11EdgeS001G032082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G032082P02AtanArgument = q11EdgeS001G032082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G032082P02AtanArgument = N3.frac (9521926770202722879029) (637354964050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt5 : (0 : Int) * 637354964050000000000 ≤ (9521926770202722879029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9521926770202722879029 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G032082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G032082P02AtanMagnitude = N3.frac (9521926770202722879029) (637354964050000000000) := rfl
  have hInt8 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9521926770202722879029 : Int) * 637354964050000000000 = (9521926770202722879029 : Int) * 637354964050000000000 := rfl
  have hBridge11 : q11EdgeS001G032082P02AtanArgument = q11EdgeS001G032082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G032082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G032082P02AtanMagnitude = q11EdgeS001G032082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G032082P02AtanMagnitude = N3.frac (9521926770202722879029) (637354964050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt5 : (1 : Int) * 637354964050000000000 < (9521926770202722879029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8884571806152722879028 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G032082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9521926770202722879029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9521926770202722879029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 637354964050000000000 * (9521926770202722879029 : Int) = (637354964050000000000 : Int) * 1 * (9521926770202722879029 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G032082P02AtanMagnitude) = N3.frac (637354964050000000000) (9521926770202722879029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G032082P02AtanReduced = N3.frac (637354964050000000000) (9521926770202722879029) := rfl
  have hInt14 : (9521926770202722879029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9521926770202722879029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (637354964050000000000 : Int) * 9521926770202722879029 = (637354964050000000000 : Int) * 9521926770202722879029 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G032082P02AtanMagnitude) = q11EdgeS001G032082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G032082P02AtanIndex_exact : atIdx q11EdgeS001G032082P02AtanReduced = q11EdgeS001G032082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G032082P02AtanReduced = N3.frac (637354964050000000000) (9521926770202722879029) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9521926770202722879029 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9521926770202722879028 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (637354964050000000000 : Int) * 8 < (1 : Int) * 9521926770202722879029 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4423087057802722879028 rfl
  have hBridge13 : q11EdgeS001G032082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G032082P02AtanIndex]
theorem q11EdgeS001G032082P02AtanRatio_exact : (q11EdgeS001G032082P02AtanReduced - (q11EdgeS001G032082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G032082P02AtanReduced * ((q11EdgeS001G032082P02AtanIndex : Rat) / 4)) = q11EdgeS001G032082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G032082P02AtanReduced = N3.frac (637354964050000000000) (9521926770202722879029) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G032082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G032082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G032082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G032082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9521926770202722879029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9521926770202722879029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((637354964050000000000 : Int) * 1 - (0 : Int) * 9521926770202722879029) * (9521926770202722879029 : Int) = (637354964050000000000 : Int) * 9521926770202722879029 * 1 := rfl
  have hBridge16 : (q11EdgeS001G032082P02AtanReduced - ((q11EdgeS001G032082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (637354964050000000000) (9521926770202722879029) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9521926770202722879029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (637354964050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9521926770202722879029 * 1 := rfl
  have hBridge22 : (q11EdgeS001G032082P02AtanReduced * ((q11EdgeS001G032082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G032082P02AtanReduced * ((q11EdgeS001G032082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9521926770202722879029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9521926770202722879029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (637354964050000000000 : Int) * 1 * (9521926770202722879029 : Int) = (637354964050000000000 : Int) * 9521926770202722879029 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082P02AtanReduced - ((q11EdgeS001G032082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082P02AtanReduced * ((q11EdgeS001G032082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (637354964050000000000) (9521926770202722879029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G032082P02AtanRatio = N3.frac (637354964050000000000) (9521926770202722879029) := rfl
  have hInt35 : (9521926770202722879029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9521926770202722879029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (637354964050000000000 : Int) * 9521926770202722879029 = (637354964050000000000 : Int) * 9521926770202722879029 := rfl
  have hBridge38 : ((q11EdgeS001G032082P02AtanReduced - ((q11EdgeS001G032082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082P02AtanReduced * ((q11EdgeS001G032082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G032082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G032082P02AtanDown_exact : rdn q11EdgeS001G032082P02AtanRatio = q11EdgeS001G032082P02AtanDown := by
  have hBridge1 : q11EdgeS001G032082P02AtanRatio = N3.frac (637354964050000000000) (9521926770202722879029) := rfl
  have hInt2 : 0 < (9521926770202722879029 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (73596364570 : Int) * 9521926770202722879029 ≤ (637354964050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5047255641101708397470 rfl
  have hInt4 : (637354964050000000000 : Int) * 1099511627776 < ((73596364570 : Int)+1) * 9521926770202722879029 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4474671129101014481558 rfl
  have hBridge5 : (rdn q11EdgeS001G032082P02AtanRatio) = N3.frac (73596364570) 1099511627776 := root129_rdn_cert (73596364570 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082P02AtanDown = N3.frac (36798182285) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73596364570 : Int) * 549755813888 = (36798182285 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G032082P02AtanRatio) = q11EdgeS001G032082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G032082P02AtanUp_exact : rup q11EdgeS001G032082P02AtanRatio = q11EdgeS001G032082P02AtanUp := by
  have hBridge1 : q11EdgeS001G032082P02AtanRatio = N3.frac (637354964050000000000) (9521926770202722879029) := rfl
  have hInt2 : 0 < (9521926770202722879029 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((73596364571 : Int)-1) * 9521926770202722879029 < (637354964050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5047255641101708397469 rfl
  have hInt4 : (637354964050000000000 : Int) * 1099511627776 ≤ (73596364571 : Int) * 9521926770202722879029 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4474671129101014481559 rfl
  have hBridge5 : (rup q11EdgeS001G032082P02AtanRatio) = N3.frac (73596364571) 1099511627776 := root129_rup_cert (73596364571 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082P02AtanUp = N3.frac (73596364571) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73596364571 : Int) * 1099511627776 = (73596364571 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G032082P02AtanRatio) = q11EdgeS001G032082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G032082P02AtanH0 : Rat := ((1744954875466670483922355910493304099734341502511654373849566404662554845247540516450188156205342339737780121784492997257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS001G032082P02AtanH1 : Rat := ((1922229820949237494057203453711084430774919841813654769165464730775620555503201414968558371630111 : Rat) / (693 * 2 ^ 312))
def q11EdgeS001G032082P02AtanH2 : Rat := ((19070627254796242562340553583755539249972252558192035162503473058222284637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G032082P02AtanH3 : Rat := ((9011644379068958821550319503117003539506109976239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G032082P02AtanH4 : Rat := ((3312359047964909440050959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G032082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082P02AtanP1 : Rat := ((1354106219480087821225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G032082P02AtanP2 : Rat := ((1833603653634655770004349712638567560500625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G032082P02AtanP3 : Rat := ((2482894111448100115150785043709010195239159811912583426500765625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G032082P02AtanP4 : Rat := ((3362102358622358685957794864366969535690325591179379604081709118463719369700625390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G032082P02AtanP5 : Rat := ((4552643714339208565190559771477506685201245134396367755828968533731520971939839461044020321180070791015625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G032082P02AtanP6 : Rat := ((6164763168663650595293405837302104838671851386623250116408564293330936121530909930585308038301213256784472045621828711181640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G032082P02AtanH6_exact : hsum (-q11EdgeS001G032082P02AtanDown ^ 2) 6 0 = q11EdgeS001G032082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G032082P02AtanDown = N3.frac (36798182285) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36798182285 : Int) * (36798182285 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1354106219480087821225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanDown) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P02AtanDown ^ 2) = (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanDown) := pow_two q11EdgeS001G032082P02AtanDown
  have hBridge8 : (q11EdgeS001G032082P02AtanDown ^ 2) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P02AtanDown ^ 2)) = N3.frac (-1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G032082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G032082P02AtanH5_exact : hsum (-q11EdgeS001G032082P02AtanDown ^ 2) 5 1 = q11EdgeS001G032082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G032082P02AtanDown = N3.frac (36798182285) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36798182285 : Int) * (36798182285 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1354106219480087821225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanDown) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P02AtanDown ^ 2) = (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanDown) := pow_two q11EdgeS001G032082P02AtanDown
  have hBridge8 : (q11EdgeS001G032082P02AtanDown ^ 2) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P02AtanDown ^ 2)) = N3.frac (-1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1354106219480087821225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P02AtanDown ^ 2)) * q11EdgeS001G032082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082P02AtanDown ^ 2)) * q11EdgeS001G032082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082P02AtanDown ^ 2)) * q11EdgeS001G032082P02AtanH6)) = q11EdgeS001G032082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P02AtanDown ^ 2) 5 0 q11EdgeS001G032082P02AtanH6 q11EdgeS001G032082P02AtanH5 q11EdgeS001G032082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6a3522a0c67a7312 : q11EdgeS001G032082P02AtanH4 = N3.frac (3312359047964909440050959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G032082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P02AtanH4_exact : hsum (-q11EdgeS001G032082P02AtanDown ^ 2) 4 2 = q11EdgeS001G032082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G032082P02AtanDown = N3.frac (36798182285) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36798182285 : Int) * (36798182285 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1354106219480087821225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanDown) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P02AtanDown ^ 2) = (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanDown) := pow_two q11EdgeS001G032082P02AtanDown
  have hBridge8 : (q11EdgeS001G032082P02AtanDown ^ 2) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P02AtanDown ^ 2)) = N3.frac (-1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P02AtanH4 = N3.frac (3312359047964909440050959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6a3522a0c67a7312
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1354106219480087821225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1354106219480087821225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P02AtanDown ^ 2)) * q11EdgeS001G032082P02AtanH5) = N3.frac (-1354106219480087821225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1354106219480087821225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3312359047964909440050959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082P02AtanDown ^ 2)) * q11EdgeS001G032082P02AtanH5)) = N3.frac (3312359047964909440050959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3312359047964909440050959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3312359047964909440050959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082P02AtanDown ^ 2)) * q11EdgeS001G032082P02AtanH5)) = q11EdgeS001G032082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P02AtanDown ^ 2) 4 1 q11EdgeS001G032082P02AtanH5 q11EdgeS001G032082P02AtanH4 q11EdgeS001G032082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4c65c58ce1c54faa : q11EdgeS001G032082P02AtanH3 = N3.frac (9011644379068958821550319503117003539506109976239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G032082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P02AtanH3_exact : hsum (-q11EdgeS001G032082P02AtanDown ^ 2) 3 3 = q11EdgeS001G032082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G032082P02AtanDown = N3.frac (36798182285) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36798182285 : Int) * (36798182285 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1354106219480087821225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanDown) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P02AtanDown ^ 2) = (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanDown) := pow_two q11EdgeS001G032082P02AtanDown
  have hBridge8 : (q11EdgeS001G032082P02AtanDown ^ 2) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P02AtanDown ^ 2)) = N3.frac (-1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P02AtanH3 = N3.frac (9011644379068958821550319503117003539506109976239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4c65c58ce1c54faa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P02AtanH4 = N3.frac (3312359047964909440050959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6a3522a0c67a7312
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1354106219480087821225 : Int) * (3312359047964909440050959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4485285988000426404997199902142520659281804775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P02AtanDown ^ 2)) * q11EdgeS001G032082P02AtanH4) = N3.frac (-4485285988000426404997199902142520659281804775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4485285988000426404997199902142520659281804775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9011644379068958821550319503117003539506109976239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082P02AtanDown ^ 2)) * q11EdgeS001G032082P02AtanH4)) = N3.frac (9011644379068958821550319503117003539506109976239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9011644379068958821550319503117003539506109976239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9011644379068958821550319503117003539506109976239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082P02AtanDown ^ 2)) * q11EdgeS001G032082P02AtanH4)) = q11EdgeS001G032082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P02AtanDown ^ 2) 3 2 q11EdgeS001G032082P02AtanH4 q11EdgeS001G032082P02AtanH3 q11EdgeS001G032082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1b01c01c621999a8 : q11EdgeS001G032082P02AtanH2 = N3.frac (19070627254796242562340553583755539249972252558192035162503473058222284637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G032082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P02AtanH2_exact : hsum (-q11EdgeS001G032082P02AtanDown ^ 2) 2 4 = q11EdgeS001G032082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G032082P02AtanDown = N3.frac (36798182285) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36798182285 : Int) * (36798182285 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1354106219480087821225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanDown) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P02AtanDown ^ 2) = (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanDown) := pow_two q11EdgeS001G032082P02AtanDown
  have hBridge8 : (q11EdgeS001G032082P02AtanDown ^ 2) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P02AtanDown ^ 2)) = N3.frac (-1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P02AtanH2 = N3.frac (19070627254796242562340553583755539249972252558192035162503473058222284637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1b01c01c621999a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P02AtanH3 = N3.frac (9011644379068958821550319503117003539506109976239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4c65c58ce1c54faa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1354106219480087821225 : Int) * (9011644379068958821550319503117003539506109976239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-12202723701440051285717933295275060844444302532855273681408818029872775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P02AtanDown ^ 2)) * q11EdgeS001G032082P02AtanH3) = N3.frac (-12202723701440051285717933295275060844444302532855273681408818029872775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-12202723701440051285717933295275060844444302532855273681408818029872775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19070627254796242562340553583755539249972252558192035162503473058222284637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082P02AtanDown ^ 2)) * q11EdgeS001G032082P02AtanH3)) = N3.frac (19070627254796242562340553583755539249972252558192035162503473058222284637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19070627254796242562340553583755539249972252558192035162503473058222284637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19070627254796242562340553583755539249972252558192035162503473058222284637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082P02AtanDown ^ 2)) * q11EdgeS001G032082P02AtanH3)) = q11EdgeS001G032082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P02AtanDown ^ 2) 2 3 q11EdgeS001G032082P02AtanH3 q11EdgeS001G032082P02AtanH2 q11EdgeS001G032082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bf0e89738ff38c1e : q11EdgeS001G032082P02AtanH1 = N3.frac (1922229820949237494057203453711084430774919841813654769165464730775620555503201414968558371630111) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G032082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P02AtanH1_exact : hsum (-q11EdgeS001G032082P02AtanDown ^ 2) 1 5 = q11EdgeS001G032082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G032082P02AtanDown = N3.frac (36798182285) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36798182285 : Int) * (36798182285 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1354106219480087821225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanDown) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P02AtanDown ^ 2) = (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanDown) := pow_two q11EdgeS001G032082P02AtanDown
  have hBridge8 : (q11EdgeS001G032082P02AtanDown ^ 2) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P02AtanDown ^ 2)) = N3.frac (-1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P02AtanH1 = N3.frac (1922229820949237494057203453711084430774919841813654769165464730775620555503201414968558371630111) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bf0e89738ff38c1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P02AtanH2 = N3.frac (19070627254796242562340553583755539249972252558192035162503473058222284637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1b01c01c621999a8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1354106219480087821225 : Int) * (19070627254796242562340553583755539249972252558192035162503473058222284637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-5164730995021213103929413965347360136114317031606128716436095032710525181673456341223824004065 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P02AtanDown ^ 2)) * q11EdgeS001G032082P02AtanH2) = N3.frac (-5164730995021213103929413965347360136114317031606128716436095032710525181673456341223824004065) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-5164730995021213103929413965347360136114317031606128716436095032710525181673456341223824004065 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1922229820949237494057203453711084430774919841813654769165464730775620555503201414968558371630111 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082P02AtanDown ^ 2)) * q11EdgeS001G032082P02AtanH2)) = N3.frac (1922229820949237494057203453711084430774919841813654769165464730775620555503201414968558371630111) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1922229820949237494057203453711084430774919841813654769165464730775620555503201414968558371630111 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1922229820949237494057203453711084430774919841813654769165464730775620555503201414968558371630111 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082P02AtanDown ^ 2)) * q11EdgeS001G032082P02AtanH2)) = q11EdgeS001G032082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P02AtanDown ^ 2) 1 4 q11EdgeS001G032082P02AtanH2 q11EdgeS001G032082P02AtanH1 q11EdgeS001G032082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cde3609f106ef91d : q11EdgeS001G032082P02AtanH0 = N3.frac (1744954875466670483922355910493304099734341502511654373849566404662554845247540516450188156205342339737780121784492997257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G032082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P02AtanH0_exact : hsum (-q11EdgeS001G032082P02AtanDown ^ 2) 0 6 = q11EdgeS001G032082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G032082P02AtanDown = N3.frac (36798182285) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36798182285 : Int) * (36798182285 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1354106219480087821225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanDown) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P02AtanDown ^ 2) = (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanDown) := pow_two q11EdgeS001G032082P02AtanDown
  have hBridge8 : (q11EdgeS001G032082P02AtanDown ^ 2) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P02AtanDown ^ 2)) = N3.frac (-1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P02AtanH0 = N3.frac (1744954875466670483922355910493304099734341502511654373849566404662554845247540516450188156205342339737780121784492997257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cde3609f106ef91d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P02AtanH1 = N3.frac (1922229820949237494057203453711084430774919841813654769165464730775620555503201414968558371630111) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bf0e89738ff38c1e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1354106219480087821225 : Int) * (1922229820949237494057203453711084430774919841813654769165464730775620555503201414968558371630111 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-2602903355817458100644076028265459748555093612029116767276304402551406761903768587257380731313438763275442841594905975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P02AtanDown ^ 2)) * q11EdgeS001G032082P02AtanH1) = N3.frac (-2602903355817458100644076028265459748555093612029116767276304402551406761903768587257380731313438763275442841594905975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-2602903355817458100644076028265459748555093612029116767276304402551406761903768587257380731313438763275442841594905975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1744954875466670483922355910493304099734341502511654373849566404662554845247540516450188156205342339737780121784492997257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082P02AtanDown ^ 2)) * q11EdgeS001G032082P02AtanH1)) = N3.frac (1744954875466670483922355910493304099734341502511654373849566404662554845247540516450188156205342339737780121784492997257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1744954875466670483922355910493304099734341502511654373849566404662554845247540516450188156205342339737780121784492997257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1744954875466670483922355910493304099734341502511654373849566404662554845247540516450188156205342339737780121784492997257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082P02AtanDown ^ 2)) * q11EdgeS001G032082P02AtanH1)) = q11EdgeS001G032082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P02AtanDown ^ 2) 0 5 q11EdgeS001G032082P02AtanH1 q11EdgeS001G032082P02AtanH0 q11EdgeS001G032082P02AtanH1_exact hBridge33
theorem q11EdgeS001G032082P02AtanP0_exact : (q11EdgeS001G032082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G032082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G032082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_71f897a072a453be : q11EdgeS001G032082P02AtanP1 = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G032082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P02AtanP1_exact : (q11EdgeS001G032082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G032082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G032082P02AtanP1 = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_71f897a072a453be
  have hBridge2 : q11EdgeS001G032082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082P02AtanDown = N3.frac (36798182285) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36798182285 : Int) * (36798182285 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1354106219480087821225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanDown) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P02AtanDown ^ 2) = (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanDown) := pow_two q11EdgeS001G032082P02AtanDown
  have hBridge10 : (q11EdgeS001G032082P02AtanDown ^ 2) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1354106219480087821225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1354106219480087821225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P02AtanP0 * (q11EdgeS001G032082P02AtanDown ^ 2)) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1354106219480087821225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1354106219480087821225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P02AtanP0 * (q11EdgeS001G032082P02AtanDown ^ 2)) = q11EdgeS001G032082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P02AtanDown ^ 2) 0 q11EdgeS001G032082P02AtanP0 q11EdgeS001G032082P02AtanP1 q11EdgeS001G032082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0cb08c1babd22625 : q11EdgeS001G032082P02AtanP2 = N3.frac (1833603653634655770004349712638567560500625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G032082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P02AtanP2_exact : (q11EdgeS001G032082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G032082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G032082P02AtanP2 = N3.frac (1833603653634655770004349712638567560500625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0cb08c1babd22625
  have hBridge2 : q11EdgeS001G032082P02AtanP1 = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_71f897a072a453be
  have hBridge3 : q11EdgeS001G032082P02AtanDown = N3.frac (36798182285) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36798182285 : Int) * (36798182285 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1354106219480087821225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanDown) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P02AtanDown ^ 2) = (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanDown) := pow_two q11EdgeS001G032082P02AtanDown
  have hBridge10 : (q11EdgeS001G032082P02AtanDown ^ 2) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1354106219480087821225 : Int) * (1354106219480087821225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1833603653634655770004349712638567560500625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P02AtanP1 * (q11EdgeS001G032082P02AtanDown ^ 2)) = N3.frac (1833603653634655770004349712638567560500625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1833603653634655770004349712638567560500625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1833603653634655770004349712638567560500625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P02AtanP1 * (q11EdgeS001G032082P02AtanDown ^ 2)) = q11EdgeS001G032082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P02AtanDown ^ 2) 1 q11EdgeS001G032082P02AtanP1 q11EdgeS001G032082P02AtanP2 q11EdgeS001G032082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e264467bf0f8e08f : q11EdgeS001G032082P02AtanP3 = N3.frac (2482894111448100115150785043709010195239159811912583426500765625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G032082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P02AtanP3_exact : (q11EdgeS001G032082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G032082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G032082P02AtanP3 = N3.frac (2482894111448100115150785043709010195239159811912583426500765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e264467bf0f8e08f
  have hBridge2 : q11EdgeS001G032082P02AtanP2 = N3.frac (1833603653634655770004349712638567560500625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0cb08c1babd22625
  have hBridge3 : q11EdgeS001G032082P02AtanDown = N3.frac (36798182285) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36798182285 : Int) * (36798182285 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1354106219480087821225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanDown) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P02AtanDown ^ 2) = (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanDown) := pow_two q11EdgeS001G032082P02AtanDown
  have hBridge10 : (q11EdgeS001G032082P02AtanDown ^ 2) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1833603653634655770004349712638567560500625 : Int) * (1354106219480087821225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2482894111448100115150785043709010195239159811912583426500765625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P02AtanP2 * (q11EdgeS001G032082P02AtanDown ^ 2)) = N3.frac (2482894111448100115150785043709010195239159811912583426500765625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2482894111448100115150785043709010195239159811912583426500765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2482894111448100115150785043709010195239159811912583426500765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P02AtanP2 * (q11EdgeS001G032082P02AtanDown ^ 2)) = q11EdgeS001G032082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P02AtanDown ^ 2) 2 q11EdgeS001G032082P02AtanP2 q11EdgeS001G032082P02AtanP3 q11EdgeS001G032082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_810f9491d44961ef : q11EdgeS001G032082P02AtanP4 = N3.frac (3362102358622358685957794864366969535690325591179379604081709118463719369700625390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G032082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P02AtanP4_exact : (q11EdgeS001G032082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G032082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G032082P02AtanP4 = N3.frac (3362102358622358685957794864366969535690325591179379604081709118463719369700625390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_810f9491d44961ef
  have hBridge2 : q11EdgeS001G032082P02AtanP3 = N3.frac (2482894111448100115150785043709010195239159811912583426500765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e264467bf0f8e08f
  have hBridge3 : q11EdgeS001G032082P02AtanDown = N3.frac (36798182285) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36798182285 : Int) * (36798182285 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1354106219480087821225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanDown) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P02AtanDown ^ 2) = (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanDown) := pow_two q11EdgeS001G032082P02AtanDown
  have hBridge10 : (q11EdgeS001G032082P02AtanDown ^ 2) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2482894111448100115150785043709010195239159811912583426500765625 : Int) * (1354106219480087821225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3362102358622358685957794864366969535690325591179379604081709118463719369700625390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P02AtanP3 * (q11EdgeS001G032082P02AtanDown ^ 2)) = N3.frac (3362102358622358685957794864366969535690325591179379604081709118463719369700625390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3362102358622358685957794864366969535690325591179379604081709118463719369700625390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3362102358622358685957794864366969535690325591179379604081709118463719369700625390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P02AtanP3 * (q11EdgeS001G032082P02AtanDown ^ 2)) = q11EdgeS001G032082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P02AtanDown ^ 2) 3 q11EdgeS001G032082P02AtanP3 q11EdgeS001G032082P02AtanP4 q11EdgeS001G032082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_15fb1005aee2921f : q11EdgeS001G032082P02AtanP5 = N3.frac (4552643714339208565190559771477506685201245134396367755828968533731520971939839461044020321180070791015625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G032082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P02AtanP5_exact : (q11EdgeS001G032082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G032082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G032082P02AtanP5 = N3.frac (4552643714339208565190559771477506685201245134396367755828968533731520971939839461044020321180070791015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_15fb1005aee2921f
  have hBridge2 : q11EdgeS001G032082P02AtanP4 = N3.frac (3362102358622358685957794864366969535690325591179379604081709118463719369700625390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_810f9491d44961ef
  have hBridge3 : q11EdgeS001G032082P02AtanDown = N3.frac (36798182285) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36798182285 : Int) * (36798182285 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1354106219480087821225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanDown) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P02AtanDown ^ 2) = (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanDown) := pow_two q11EdgeS001G032082P02AtanDown
  have hBridge10 : (q11EdgeS001G032082P02AtanDown ^ 2) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3362102358622358685957794864366969535690325591179379604081709118463719369700625390625 : Int) * (1354106219480087821225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4552643714339208565190559771477506685201245134396367755828968533731520971939839461044020321180070791015625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P02AtanP4 * (q11EdgeS001G032082P02AtanDown ^ 2)) = N3.frac (4552643714339208565190559771477506685201245134396367755828968533731520971939839461044020321180070791015625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4552643714339208565190559771477506685201245134396367755828968533731520971939839461044020321180070791015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4552643714339208565190559771477506685201245134396367755828968533731520971939839461044020321180070791015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P02AtanP4 * (q11EdgeS001G032082P02AtanDown ^ 2)) = q11EdgeS001G032082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P02AtanDown ^ 2) 4 q11EdgeS001G032082P02AtanP4 q11EdgeS001G032082P02AtanP5 q11EdgeS001G032082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_067300b5342cd5b0 : q11EdgeS001G032082P02AtanP6 = N3.frac (6164763168663650595293405837302104838671851386623250116408564293330936121530909930585308038301213256784472045621828711181640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G032082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P02AtanP6_exact : (q11EdgeS001G032082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G032082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G032082P02AtanP6 = N3.frac (6164763168663650595293405837302104838671851386623250116408564293330936121530909930585308038301213256784472045621828711181640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_067300b5342cd5b0
  have hBridge2 : q11EdgeS001G032082P02AtanP5 = N3.frac (4552643714339208565190559771477506685201245134396367755828968533731520971939839461044020321180070791015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_15fb1005aee2921f
  have hBridge3 : q11EdgeS001G032082P02AtanDown = N3.frac (36798182285) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36798182285 : Int) * (36798182285 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1354106219480087821225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanDown) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P02AtanDown ^ 2) = (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanDown) := pow_two q11EdgeS001G032082P02AtanDown
  have hBridge10 : (q11EdgeS001G032082P02AtanDown ^ 2) = N3.frac (1354106219480087821225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4552643714339208565190559771477506685201245134396367755828968533731520971939839461044020321180070791015625 : Int) * (1354106219480087821225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (6164763168663650595293405837302104838671851386623250116408564293330936121530909930585308038301213256784472045621828711181640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P02AtanP5 * (q11EdgeS001G032082P02AtanDown ^ 2)) = N3.frac (6164763168663650595293405837302104838671851386623250116408564293330936121530909930585308038301213256784472045621828711181640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6164763168663650595293405837302104838671851386623250116408564293330936121530909930585308038301213256784472045621828711181640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (6164763168663650595293405837302104838671851386623250116408564293330936121530909930585308038301213256784472045621828711181640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P02AtanP5 * (q11EdgeS001G032082P02AtanDown ^ 2)) = q11EdgeS001G032082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P02AtanDown ^ 2) 5 q11EdgeS001G032082P02AtanP5 q11EdgeS001G032082P02AtanP6 q11EdgeS001G032082P02AtanP5_exact hBridge19
def q11EdgeS001G032082P02AtanSeries : QI := ⟨((252286249809582263615152068276848699164720189741270290434038355051632831617797071470868511225799132625785193844522944611323949793930399463798900228400826015 : Rat) / (9009 * 2 ^ 507)), ((252286249813015663077274526576199745394493703211033236678186264867655894988379478713466023816633460893115766143276504150755650784275497624230273541672843617 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G032082P02AtanShifted : QI := ⟨((252286249809582263615152068276848699164720189741270290434038355051632831617797071470868511225799132625785193844522944611323949793930399463798900228400826015 : Rat) / (9009 * 2 ^ 507)), ((252286249813015663077274526576199745394493703211033236678186264867655894988379478713466023816633460893115766143276504150755650784275497624230273541672843617 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G032082P02AtanPositive : QI := ⟨((541403315799033312892513794151052690465873822894624706472500420642903718612947859225686750297025461300608968859879864503694823109952537422179059227452524383900846429007471 : Rat) / (859165191650390625 * 2 ^ 507)), ((541403315799360747382812641629035622096792398381393776557266096746439973935518048633141381815274262019764693925710339804728415085948594829124619473192844757994012731806097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G032082P02AtanValue : QI := ⟨((1653622079857 : Rat) / 1099511627776), ((1653622079859 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0d9eb8a976ec27c0 : q11EdgeS001G032082P02AtanSeries.lo = N3.frac (252286249809582263615152068276848699164720189741270290434038355051632831617797071470868511225799132625785193844522944611323949793930399463798900228400826015) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G032082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_57cca6ddaf1ba374 : q11EdgeS001G032082P02AtanSeries.hi = N3.frac (252286249813015663077274526576199745394493703211033236678186264867655894988379478713466023816633460893115766143276504150755650784275497624230273541672843617) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G032082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P02AtanSeries_exact : atser q11EdgeS001G032082P02AtanRatio = q11EdgeS001G032082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G032082P02AtanRatio q11EdgeS001G032082P02AtanDown q11EdgeS001G032082P02AtanUp q11EdgeS001G032082P02AtanH0 q11EdgeS001G032082P02AtanP6 q11EdgeS001G032082P02AtanSeries
    q11EdgeS001G032082P02AtanDown_exact q11EdgeS001G032082P02AtanUp_exact q11EdgeS001G032082P02AtanH0_exact q11EdgeS001G032082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P02AtanDown = N3.frac (36798182285) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G032082P02AtanUp = N3.frac (73596364571) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G032082P02AtanH0 = N3.frac (1744954875466670483922355910493304099734341502511654373849566404662554845247540516450188156205342339737780121784492997257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cde3609f106ef91d
  have hBridge7 : q11EdgeS001G032082P02AtanP6 = N3.frac (6164763168663650595293405837302104838671851386623250116408564293330936121530909930585308038301213256784472045621828711181640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_067300b5342cd5b0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (36798182285 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36798182285 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G032082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (36798182285 : Int) * (1744954875466670483922355910493304099734341502511654373849566404662554845247540516450188156205342339737780121784492997257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (64211167586522014909404014580979748533962118683864642985833881726984767109228961872257064894592241308499232022675272799369090992245 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanH0) = N3.frac (64211167586522014909404014580979748533962118683864642985833881726984767109228961872257064894592241308499232022675272799369090992245) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (36798182285 : Int) * (6164763168663650595293405837302104838671851386623250116408564293330936121530909930585308038301213256784472045621828711181640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (226852078824339214459155511059525906467627304623392368402749818401133997229785336887594861936283807159813515292278889089108629464111328125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanP6) = N3.frac (226852078824339214459155511059525906467627304623392368402749818401133997229785336887594861936283807159813515292278889089108629464111328125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (226852078824339214459155511059525906467627304623392368402749818401133997229785336887594861936283807159813515292278889089108629464111328125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (226852078824339214459155511059525906467627304623392368402749818401133997229785336887594861936283807159813515292278889089108629464111328125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanP6) / (13 : Rat)) = N3.frac (226852078824339214459155511059525906467627304623392368402749818401133997229785336887594861936283807159813515292278889089108629464111328125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((64211167586522014909404014580979748533962118683864642985833881726984767109228961872257064894592241308499232022675272799369090992245 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (226852078824339214459155511059525906467627304623392368402749818401133997229785336887594861936283807159813515292278889089108629464111328125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (252286249809582263615152068276848699164720189741270290434038355051632831617797071470868511225799132625785193844522944611323949793930399463798900228400826015 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanH0) - ((q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanP6) / (13 : Rat))) = N3.frac (252286249809582263615152068276848699164720189741270290434038355051632831617797071470868511225799132625785193844522944611323949793930399463798900228400826015) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((64211167586522014909404014580979748533962118683864642985833881726984767109228961872257064894592241308499232022675272799369090992245 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (226852078824339214459155511059525906467627304623392368402749818401133997229785336887594861936283807159813515292278889089108629464111328125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (252286249809582578032133318810999939554258518244176654565482563073455437829045375442588671708276058832263837533879668112856144892470676968359337486701607265 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanH0) + ((q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanP6) / (13 : Rat))) = N3.frac (252286249809582578032133318810999939554258518244176654565482563073455437829045375442588671708276058832263837533879668112856144892470676968359337486701607265) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((73596364571 : Int) * 549755813888 - (36798182285 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G032082P02AtanUp - q11EdgeS001G032082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((252286249809582578032133318810999939554258518244176654565482563073455437829045375442588671708276058832263837533879668112856144892470676968359337486701607265 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (252286249813015663077274526576199745394493703211033236678186264867655894988379478713466023816633460893115766143276504150755650784275497624230273541672843617 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanH0) + ((q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G032082P02AtanUp - q11EdgeS001G032082P02AtanDown)) = N3.frac (252286249813015663077274526576199745394493703211033236678186264867655894988379478713466023816633460893115766143276504150755650784275497624230273541672843617) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G032082P02AtanSeries.lo = N3.frac (252286249809582263615152068276848699164720189741270290434038355051632831617797071470868511225799132625785193844522944611323949793930399463798900228400826015) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0d9eb8a976ec27c0
  have hBridge52 : q11EdgeS001G032082P02AtanSeries.hi = N3.frac (252286249813015663077274526576199745394493703211033236678186264867655894988379478713466023816633460893115766143276504150755650784275497624230273541672843617) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_57cca6ddaf1ba374
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (252286249809582263615152068276848699164720189741270290434038355051632831617797071470868511225799132625785193844522944611323949793930399463798900228400826015 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (252286249809582263615152068276848699164720189741270290434038355051632831617797071470868511225799132625785193844522944611323949793930399463798900228400826015 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanH0) - ((q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanP6) / (13 : Rat))) = q11EdgeS001G032082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (252286249813015663077274526576199745394493703211033236678186264867655894988379478713466023816633460893115766143276504150755650784275497624230273541672843617 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (252286249813015663077274526576199745394493703211033236678186264867655894988379478713466023816633460893115766143276504150755650784275497624230273541672843617 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanH0) + ((q11EdgeS001G032082P02AtanDown * q11EdgeS001G032082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G032082P02AtanUp - q11EdgeS001G032082P02AtanDown)) = q11EdgeS001G032082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_aae82429791f962e : q11EdgeS001G032082P02AtanShifted.lo = N3.frac (252286249809582263615152068276848699164720189741270290434038355051632831617797071470868511225799132625785193844522944611323949793930399463798900228400826015) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G032082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a1240849c78c2c75 : q11EdgeS001G032082P02AtanShifted.hi = N3.frac (252286249813015663077274526576199745394493703211033236678186264867655894988379478713466023816633460893115766143276504150755650784275497624230273541672843617) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G032082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P02AtanShifted_exact : atanS q11EdgeS001G032082P02AtanReduced = q11EdgeS001G032082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G032082P02AtanReduced q11EdgeS001G032082P02AtanRatio q11EdgeS001G032082P02AtanIndex q11EdgeS001G032082P02AtanSeries q11EdgeS001G032082P02AtanShifted
    q11EdgeS001G032082P02AtanIndex_exact q11EdgeS001G032082P02AtanRatio_exact q11EdgeS001G032082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P02AtanSeries.lo = N3.frac (252286249809582263615152068276848699164720189741270290434038355051632831617797071470868511225799132625785193844522944611323949793930399463798900228400826015) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0d9eb8a976ec27c0
  have hBridge5 : q11EdgeS001G032082P02AtanSeries.hi = N3.frac (252286249813015663077274526576199745394493703211033236678186264867655894988379478713466023816633460893115766143276504150755650784275497624230273541672843617) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_57cca6ddaf1ba374
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (252286249809582263615152068276848699164720189741270290434038355051632831617797071470868511225799132625785193844522944611323949793930399463798900228400826015 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (252286249809582263615152068276848699164720189741270290434038355051632831617797071470868511225799132625785193844522944611323949793930399463798900228400826015 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G032082P02AtanSeries.lo) = N3.frac (252286249809582263615152068276848699164720189741270290434038355051632831617797071470868511225799132625785193844522944611323949793930399463798900228400826015) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (252286249813015663077274526576199745394493703211033236678186264867655894988379478713466023816633460893115766143276504150755650784275497624230273541672843617 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (252286249813015663077274526576199745394493703211033236678186264867655894988379478713466023816633460893115766143276504150755650784275497624230273541672843617 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G032082P02AtanSeries.hi) = N3.frac (252286249813015663077274526576199745394493703211033236678186264867655894988379478713466023816633460893115766143276504150755650784275497624230273541672843617) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G032082P02AtanShifted.lo = N3.frac (252286249809582263615152068276848699164720189741270290434038355051632831617797071470868511225799132625785193844522944611323949793930399463798900228400826015) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aae82429791f962e
  have hBridge17 : q11EdgeS001G032082P02AtanShifted.hi = N3.frac (252286249813015663077274526576199745394493703211033236678186264867655894988379478713466023816633460893115766143276504150755650784275497624230273541672843617) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1240849c78c2c75
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (252286249809582263615152068276848699164720189741270290434038355051632831617797071470868511225799132625785193844522944611323949793930399463798900228400826015 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (252286249809582263615152068276848699164720189741270290434038355051632831617797071470868511225799132625785193844522944611323949793930399463798900228400826015 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G032082P02AtanSeries.lo) = q11EdgeS001G032082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (252286249813015663077274526576199745394493703211033236678186264867655894988379478713466023816633460893115766143276504150755650784275497624230273541672843617 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (252286249813015663077274526576199745394493703211033236678186264867655894988379478713466023816633460893115766143276504150755650784275497624230273541672843617 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G032082P02AtanSeries.hi) = q11EdgeS001G032082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G032082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4d050bfc22c9d21c : q11EdgeS001G032082P02AtanPositive.lo = N3.frac (541403315799033312892513794151052690465873822894624706472500420642903718612947859225686750297025461300608968859879864503694823109952537422179059227452524383900846429007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G032082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c7f824f9d94db86c : q11EdgeS001G032082P02AtanPositive.hi = N3.frac (541403315799360747382812641629035622096792398381393776557266096746439973935518048633141381815274262019764693925710339804728415085948594829124619473192844757994012731806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G032082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P02AtanPositive_exact : atanP q11EdgeS001G032082P02AtanMagnitude = q11EdgeS001G032082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G032082P02AtanMagnitude q11EdgeS001G032082P02AtanReduced q11EdgeS001G032082P02AtanShifted q11EdgeS001G032082P02AtanPositive
    q11EdgeS001G032082P02AtanReduced_exact q11EdgeS001G032082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P02AtanMagnitude = N3.frac (9521926770202722879029) (637354964050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt7 : (1 : Int) * 637354964050000000000 < (9521926770202722879029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8884571806152722879028 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G032082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G032082P02AtanShifted.lo = N3.frac (252286249809582263615152068276848699164720189741270290434038355051632831617797071470868511225799132625785193844522944611323949793930399463798900228400826015) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aae82429791f962e
  have hBridge24 : q11EdgeS001G032082P02AtanShifted.hi = N3.frac (252286249813015663077274526576199745394493703211033236678186264867655894988379478713466023816633460893115766143276504150755650784275497624230273541672843617) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1240849c78c2c75
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (252286249813015663077274526576199745394493703211033236678186264867655894988379478713466023816633460893115766143276504150755650784275497624230273541672843617 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (541403315799033312892513794151052690465873822894624706472500420642903718612947859225686750297025461300608968859879864503694823109952537422179059227452524383900846429007471 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082P02AtanShifted.hi) = N3.frac (541403315799033312892513794151052690465873822894624706472500420642903718612947859225686750297025461300608968859879864503694823109952537422179059227452524383900846429007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (252286249809582263615152068276848699164720189741270290434038355051632831617797071470868511225799132625785193844522944611323949793930399463798900228400826015 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (541403315799360747382812641629035622096792398381393776557266096746439973935518048633141381815274262019764693925710339804728415085948594829124619473192844757994012731806097 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082P02AtanShifted.lo) = N3.frac (541403315799360747382812641629035622096792398381393776557266096746439973935518048633141381815274262019764693925710339804728415085948594829124619473192844757994012731806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G032082P02AtanPositive.lo = N3.frac (541403315799033312892513794151052690465873822894624706472500420642903718612947859225686750297025461300608968859879864503694823109952537422179059227452524383900846429007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d050bfc22c9d21c
  have hBridge46 : q11EdgeS001G032082P02AtanPositive.hi = N3.frac (541403315799360747382812641629035622096792398381393776557266096746439973935518048633141381815274262019764693925710339804728415085948594829124619473192844757994012731806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c7f824f9d94db86c
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (541403315799033312892513794151052690465873822894624706472500420642903718612947859225686750297025461300608968859879864503694823109952537422179059227452524383900846429007471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (541403315799033312892513794151052690465873822894624706472500420642903718612947859225686750297025461300608968859879864503694823109952537422179059227452524383900846429007471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082P02AtanShifted.hi) = q11EdgeS001G032082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (541403315799360747382812641629035622096792398381393776557266096746439973935518048633141381815274262019764693925710339804728415085948594829124619473192844757994012731806097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (541403315799360747382812641629035622096792398381393776557266096746439973935518048633141381815274262019764693925710339804728415085948594829124619473192844757994012731806097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082P02AtanShifted.lo) = q11EdgeS001G032082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G032082P02AtanValue_exact : atanI q11EdgeS001G032082P02AtanArgument = q11EdgeS001G032082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G032082P02AtanArgument q11EdgeS001G032082P02AtanMagnitude q11EdgeS001G032082P02AtanPositive q11EdgeS001G032082P02AtanValue
    q11EdgeS001G032082P02AtanMagnitude_exact q11EdgeS001G032082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P02AtanArgument = N3.frac (9521926770202722879029) (637354964050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt7 : (0 : Int) * 637354964050000000000 ≤ (9521926770202722879029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9521926770202722879029 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G032082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082P02AtanPositive.lo = N3.frac (541403315799033312892513794151052690465873822894624706472500420642903718612947859225686750297025461300608968859879864503694823109952537422179059227452524383900846429007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d050bfc22c9d21c
  have hBridge10 : q11EdgeS001G032082P02AtanPositive.hi = N3.frac (541403315799360747382812641629035622096792398381393776557266096746439973935518048633141381815274262019764693925710339804728415085948594829124619473192844757994012731806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c7f824f9d94db86c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1653622079857 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (541403315799033312892513794151052690465873822894624706472500420642903718612947859225686750297025461300608968859879864503694823109952537422179059227452524383900846429007471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 52935686791480313649324690501551785628550523227834947967197332863240768108192965842010028847476301688385323333046387421351176673894217011662203884104785742201263275114496 rfl
  have hInt13 : (541403315799033312892513794151052690465873822894624706472500420642903718612947859225686750297025461300608968859879864503694823109952537422179059227452524383900846429007471 : Int) * 1099511627776 < ((1653622079857 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 307049371637918393710890470371493145552110221313204733288356523767350899028156070595287093488510887664304351194604841579161985731158047466089709019370414257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G032082P02AtanPositive.lo) = N3.frac (1653622079857) 1099511627776 := root129_rdn_cert (1653622079857 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1653622079859 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (541403315799360747382812641629035622096792398381393776557266096746439973935518048633141381815274262019764693925710339804728415085948594829124619473192844757994012731806097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 52968657780572277502875008284308238020481578597330098843976675783342008374918738904726034190239803896486304312603487204475412737896546544124515695544127210190240871350271 rfl
  have hInt17 : (541403315799360747382812641629035622096792398381393776557266096746439973935518048633141381815274262019764693925710339804728415085948594829124619473192844757994012731806097 : Int) * 1099511627776 ≤ (1653622079859 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 307016400648826429857340152588736693160179165943709582411577180847249658761430297532571088145747385456203370215047741796037749667155717933627397207931072789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G032082P02AtanPositive.hi) = N3.frac (1653622079859) 1099511627776 := root129_rup_cert (1653622079859 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G032082P02AtanValue.lo = N3.frac (1653622079857) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G032082P02AtanValue.hi = N3.frac (1653622079859) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1653622079857 : Int) * 1099511627776 = (1653622079857 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G032082P02AtanPositive.lo) = q11EdgeS001G032082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1653622079859 : Int) * 1099511627776 = (1653622079859 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G032082P02AtanPositive.hi) = q11EdgeS001G032082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G032082P02 : EV := ⟨⟨((-534445484465 : Rat) / 1099511627776), ((-267222742231 : Rat) / 549755813888)⟩, ⟨((707316680729 : Rat) / 1099511627776), ((353658340365 : Rat) / 549755813888)⟩, ⟨((1653622079857 : Rat) / 1099511627776), ((1653622079859 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G032082P02AtU_exact : edge q11EdgeS001G032082P02U q11EdgeS001G032082Y = q11EdgeS001G032082P02 := by
  refine q11Edge082_exact q11EdgeS001G032082P02U q11EdgeS001G032082Y q11EdgeS001G032082P02LogArgument q11EdgeS001G032082P02AtanArgument q11EdgeS001G032082P02LogValue q11EdgeS001G032082P02AtanValue q11EdgeS001G032082P02
    q11EdgeS001G032082P02LogArgument_exact q11EdgeS001G032082P02AtanArgument_exact q11EdgeS001G032082P02LogValue_exact q11EdgeS001G032082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P02U = N3.frac (9521926770202722879029) (5015492509685138605000) := rfl
  have hBridge5 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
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
  have hInt17 : 0 < (5015492509685138605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5015492509685138604999 rfl
  have hInt18 : (0 : Int) * 5015492509685138605000 ≤ (9521926770202722879029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9521926770202722879029 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G032082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003098501937027721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003098501937027720 rfl
  have hInt22 : (0 : Int) * 1003098501937027721 ≤ (127470992810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127470992810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G032082P02LogValue.lo = N3.frac (707316680729) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G032082P02LogValue.hi = N3.frac (353658340365) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (707316680729 : Int) * (1099511627776 : Int) = (707316680729 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P02LogValue.lo) = N3.frac (707316680729) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (353658340365 : Int) * (549755813888 : Int) = (353658340365 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P02LogValue.hi) = N3.frac (353658340365) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G032082P02AtanValue.lo = N3.frac (1653622079857) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G032082P02AtanValue.hi = N3.frac (1653622079859) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((707316680729 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-392194947047 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P02LogValue.lo) - (1 : Rat)) = N3.frac (-392194947047) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5514592333422242192819727892480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9521926770202722879029 : Int) * (-392194947047 : Int) * (5514592333422242192819727892480000 : Int) = (-3734451565425068636995994041777363 : Int) * 5015492509685138605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P02LogValue.lo) - (1 : Rat))) = N3.frac (-3734451565425068636995994041777363) (5514592333422242192819727892480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8616550520972253426280824832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (127470992810000000 : Int) * (1653622079857 : Int) * (8616550520972253426280824832 : Int) = (1646787876968038225220078125 : Int) * 1003098501937027721 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G032082Y * q11EdgeS001G032082P02AtanValue.lo) = N3.frac (1646787876968038225220078125) (8616550520972253426280824832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5514592333422242192819727892480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8616550520972253426280824832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5514592333422242192819727892480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3734451565425068636995994041777363 : Int) * 8616550520972253426280824832 + (1646787876968038225220078125 : Int) * 5514592333422242192819727892480000) * (5514592333422242192819727892480000 : Int) = (-2680507324165524172855144041777363 : Int) * 5514592333422242192819727892480000 * 8616550520972253426280824832 := rfl
  have hBridge57 : ((q11EdgeS001G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P02AtanValue.lo)) = N3.frac (-2680507324165524172855144041777363) (5514592333422242192819727892480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((353658340365 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-196097473523 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P02LogValue.hi) - (1 : Rat)) = N3.frac (-196097473523) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9521926770202722879029 : Int) * (-196097473523 : Int) * (2757296166711121096409863946240000 : Int) = (-1867225782707773355112895659449167 : Int) * 5015492509685138605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1867225782707773355112895659449167) (2757296166711121096409863946240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8616550520972253426280824832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (127470992810000000 : Int) * (1653622079859 : Int) * (8616550520972253426280824832 : Int) = (1646787876970029959482734375 : Int) * 1003098501937027721 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G032082Y * q11EdgeS001G032082P02AtanValue.hi) = N3.frac (1646787876970029959482734375) (8616550520972253426280824832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8616550520972253426280824832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1867225782707773355112895659449167 : Int) * 8616550520972253426280824832 + (1646787876970029959482734375 : Int) * 2757296166711121096409863946240000) * (2757296166711121096409863946240000 : Int) = (-1340253662077363768078420659449167 : Int) * 2757296166711121096409863946240000 * 8616550520972253426280824832 := rfl
  have hBridge77 : ((q11EdgeS001G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P02AtanValue.hi)) = N3.frac (-1340253662077363768078420659449167) (2757296166711121096409863946240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5514592333422242192819727892480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-534445484465 : Int) * 5514592333422242192819727892480000 ≤ (-2680507324165524172855144041777363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4099455991867999076370890004365312 rfl
  have hInt80 : (-2680507324165524172855144041777363 : Int) * 1099511627776 < ((-534445484465 : Int)+1) * 5514592333422242192819727892480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1415136341554243116448837888114687 rfl
  have hBridge81 : (rdn ((q11EdgeS001G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P02AtanValue.lo))) = N3.frac (-534445484465) 1099511627776 := root129_rdn_cert (-534445484465 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2757296166711121096409863946240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-534445484462 : Int)-1) * 2757296166711121096409863946240000 < (-1340253662077363768078420659449167 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2470649457840219869932823571857407 rfl
  have hInt84 : (-1340253662077363768078420659449167 : Int) * 1099511627776 ≤ (-534445484462 : Int) * 2757296166711121096409863946240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 286646708870901226477040374382592 rfl
  have hBridge85 : (rup ((q11EdgeS001G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P02AtanValue.hi))) = N3.frac (-534445484462) 1099511627776 := root129_rup_cert (-534445484462 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G032082P02.g.lo = N3.frac (-534445484465) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-534445484465 : Int) * 1099511627776 = (-534445484465 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P02AtanValue.lo))) = q11EdgeS001G032082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G032082P02.g.hi = N3.frac (-267222742231) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-534445484462 : Int) * 549755813888 = (-267222742231 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P02AtanValue.hi))) = q11EdgeS001G032082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G032082P02.l.lo = N3.frac (707316680729) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (707316680729 : Int) * 1099511627776 = (707316680729 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P02LogValue.lo) = q11EdgeS001G032082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G032082P02.l.hi = N3.frac (353658340365) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (353658340365 : Int) * 549755813888 = (353658340365 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P02LogValue.hi) = q11EdgeS001G032082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G032082P02.a.lo = N3.frac (1653622079857) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1653622079857 : Int) * 1099511627776 = (1653622079857 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G032082P02AtanValue.lo = q11EdgeS001G032082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G032082P02.a.hi = N3.frac (1653622079859) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1653622079859 : Int) * 1099511627776 = (1653622079859 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G032082P02AtanValue.hi = q11EdgeS001G032082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G032082P02_exact : edge (q11EdgeS001G032082X - pinnedEdge 2) q11EdgeS001G032082Y = q11EdgeS001G032082P02 := by
  rw [q11EdgeS001G032082P02U_exact]
  exact q11EdgeS001G032082P02AtU_exact

end Li2Lean.P0.Q11Data
end
