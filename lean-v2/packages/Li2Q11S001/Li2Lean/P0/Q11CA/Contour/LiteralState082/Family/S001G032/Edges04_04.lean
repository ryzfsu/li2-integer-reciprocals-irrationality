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
def q11EdgeS001G032082P04U : Rat := ((8268053642781438227779 : Rat) / 5015492509685138605000)
def q11EdgeS001G032082P04LogArgument : Rat := ((68766932390110587327385518746070384287272841 : Rat) / 25155165114707730163477834798061346025000000)
def q11EdgeS001G032082P04AtanArgument : Rat := ((8268053642781438227779 : Rat) / 637354964050000000000)
theorem q11EdgeS001G032082P04U_exact : q11EdgeS001G032082X - pinnedEdge 4 = q11EdgeS001G032082P04U := by
  have hBridge1 : q11EdgeS001G032082X = N3.frac (12029673025045292181529) (5015492509685138605000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029673025045292181529 : Int) * 32 - (24 : Int) * 5015492509685138605000) * (5015492509685138605000 : Int) = (8268053642781438227779 : Int) * 5015492509685138605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G032082X - pinnedEdge 4) = N3.frac (8268053642781438227779) (5015492509685138605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G032082P04U = N3.frac (8268053642781438227779) (5015492509685138605000) := rfl
  have hInt9 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8268053642781438227779 : Int) * 5015492509685138605000 = (8268053642781438227779 : Int) * 5015492509685138605000 := rfl
  have hBridge12 : (q11EdgeS001G032082X - pinnedEdge 4) = q11EdgeS001G032082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G032082P04LogArgument_exact : q11EdgeS001G032082P04U ^ 2 + q11EdgeS001G032082Y ^ 2 = q11EdgeS001G032082P04LogArgument := by
  have hBridge1 : q11EdgeS001G032082P04U = N3.frac (8268053642781438227779) (5015492509685138605000) := rfl
  have hInt2 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8268053642781438227779 : Int) * (8268053642781438227779 : Int) * (25155165114707730163477834798061346025000000 : Int) = (68360711039911410534983018746070384287272841 : Int) * 5015492509685138605000 * 5015492509685138605000 := rfl
  have hBridge6 : (q11EdgeS001G032082P04U * q11EdgeS001G032082P04U) = N3.frac (68360711039911410534983018746070384287272841) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P04U ^ 2) = (q11EdgeS001G032082P04U * q11EdgeS001G032082P04U) := pow_two q11EdgeS001G032082P04U
  have hBridge8 : (q11EdgeS001G032082P04U ^ 2) = N3.frac (68360711039911410534983018746070384287272841) (25155165114707730163477834798061346025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68360711039911410534983018746070384287272841 : Int) * 1006206604588309206539113391922453841 + (16248854007967071696100000000000000 : Int) * 25155165114707730163477834798061346025000000) * (25155165114707730163477834798061346025000000 : Int) = (68766932390110587327385518746070384287272841 : Int) * 25155165114707730163477834798061346025000000 * 1006206604588309206539113391922453841 := rfl
  have hBridge21 : ((q11EdgeS001G032082P04U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = N3.frac (68766932390110587327385518746070384287272841) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G032082P04LogArgument = N3.frac (68766932390110587327385518746070384287272841) (25155165114707730163477834798061346025000000) := rfl
  have hInt23 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68766932390110587327385518746070384287272841 : Int) * 25155165114707730163477834798061346025000000 = (68766932390110587327385518746070384287272841 : Int) * 25155165114707730163477834798061346025000000 := rfl
  have hBridge26 : ((q11EdgeS001G032082P04U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = q11EdgeS001G032082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G032082P04AtanArgument_exact : q11EdgeS001G032082P04U / q11EdgeS001G032082Y = q11EdgeS001G032082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G032082P04U = N3.frac (8268053642781438227779) (5015492509685138605000) := rfl
  have hBridge2 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (127470992810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8268053642781438227779 : Int) * 1003098501937027721 * (637354964050000000000 : Int) = (8268053642781438227779 : Int) * 5015492509685138605000 * (127470992810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G032082P04U / q11EdgeS001G032082Y) = N3.frac (8268053642781438227779) (637354964050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G032082P04AtanArgument = N3.frac (8268053642781438227779) (637354964050000000000) := rfl
  have hInt10 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8268053642781438227779 : Int) * 637354964050000000000 = (8268053642781438227779 : Int) * 637354964050000000000 := rfl
  have hBridge13 : (q11EdgeS001G032082P04U / q11EdgeS001G032082Y) = q11EdgeS001G032082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G032082P04LogK : Int := 2
def q11EdgeS001G032082P04LogDown : Rat := ((375718274083 : Rat) / 549755813888)
def q11EdgeS001G032082P04LogUp : Rat := ((751436548167 : Rat) / 1099511627776)
def q11EdgeS001G032082P04LogY : Rat := ((-174037539805 : Rat) / 925474087971)
theorem q11EdgeS001G032082P04LogK_exact : logRed q11EdgeS001G032082P04LogArgument = q11EdgeS001G032082P04LogK := by
  have hBridge1 : q11EdgeS001G032082P04LogArgument = N3.frac (68766932390110587327385518746070384287272841) (25155165114707730163477834798061346025000000) := rfl
  have hInt2 : (25155165114707730163477834798061346025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8700459819857597967977050803582731595951239 : Int) * 68766932390110587327385518746070384287272841 + (23784536077054196746471188958895069580089861 : Int) * 25155165114707730163477834798061346025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G032082P04LogArgument.num = (68766932390110587327385518746070384287272841 : Int) ∧ q11EdgeS001G032082P04LogArgument.den = (25155165114707730163477834798061346025000000 : Nat) := N3.canonical hInt2 (-8700459819857597967977050803582731595951239) (23784536077054196746471188958895069580089861) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68766932390110587327385518746070384287272841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68766932390110587327385518746070384287272841 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68766932390110587327385518746070384287272841 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25155165114707730163477834798061346025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25155165114707730163477834798061346025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25155165114707730163477834798061346025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50310330229415460326955669596122692050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68766932390110587327385518746070384287272841 : Int) * 1 * (50310330229415460326955669596122692050000000 : Int) = (68766932390110587327385518746070384287272841 : Int) * 25155165114707730163477834798061346025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G032082P04LogArgument / pow2z (1 : Int)) = N3.frac (68766932390110587327385518746070384287272841) (50310330229415460326955669596122692050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50310330229415460326955669596122692050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50310330229415460326955669596122692049999999 rfl
  have hInt41 : (4 : Int) * 50310330229415460326955669596122692050000000 < (68766932390110587327385518746070384287272841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5059476252669920674333877853720384661818522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G032082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G032082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G032082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68766932390110587327385518746070384287272841 : Int) - (Nat.log2 25155165114707730163477834798061346025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G032082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G032082P04LogDown_exact : rdn (q11EdgeS001G032082P04LogArgument / pow2z q11EdgeS001G032082P04LogK) = q11EdgeS001G032082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G032082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G032082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P04LogArgument = N3.frac (68766932390110587327385518746070384287272841) (25155165114707730163477834798061346025000000) := rfl
  have hInt10 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100620660458830920653911339192245384100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68766932390110587327385518746070384287272841 : Int) * 1 * (100620660458830920653911339192245384100000000 : Int) = (68766932390110587327385518746070384287272841 : Int) * 25155165114707730163477834798061346025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P04LogArgument / pow2z q11EdgeS001G032082P04LogK) = N3.frac (68766932390110587327385518746070384287272841) (100620660458830920653911339192245384100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100620660458830920653911339192245384100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (751436548166 : Int) * 100620660458830920653911339192245384100000000 ≤ (68766932390110587327385518746070384287272841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45597348982076889554748528214394447146031616 rfl
  have hInt18 : (68766932390110587327385518746070384287272841 : Int) * 1099511627776 < ((751436548166 : Int)+1) * 100620660458830920653911339192245384100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55023311476754031099162810977850936953968383 rfl
  have hBridge19 : (rdn (q11EdgeS001G032082P04LogArgument / pow2z q11EdgeS001G032082P04LogK)) = N3.frac (751436548166) 1099511627776 := root129_rdn_cert (751436548166 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082P04LogDown = N3.frac (375718274083) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751436548166 : Int) * 549755813888 = (375718274083 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G032082P04LogArgument / pow2z q11EdgeS001G032082P04LogK)) = q11EdgeS001G032082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082P04LogUp_exact : rup (q11EdgeS001G032082P04LogArgument / pow2z q11EdgeS001G032082P04LogK) = q11EdgeS001G032082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G032082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G032082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P04LogArgument = N3.frac (68766932390110587327385518746070384287272841) (25155165114707730163477834798061346025000000) := rfl
  have hInt10 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100620660458830920653911339192245384100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68766932390110587327385518746070384287272841 : Int) * 1 * (100620660458830920653911339192245384100000000 : Int) = (68766932390110587327385518746070384287272841 : Int) * 25155165114707730163477834798061346025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P04LogArgument / pow2z q11EdgeS001G032082P04LogK) = N3.frac (68766932390110587327385518746070384287272841) (100620660458830920653911339192245384100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100620660458830920653911339192245384100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((751436548167 : Int)-1) * 100620660458830920653911339192245384100000000 < (68766932390110587327385518746070384287272841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45597348982076889554748528214394447146031615 rfl
  have hInt18 : (68766932390110587327385518746070384287272841 : Int) * 1099511627776 ≤ (751436548167 : Int) * 100620660458830920653911339192245384100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55023311476754031099162810977850936953968384 rfl
  have hBridge19 : (rup (q11EdgeS001G032082P04LogArgument / pow2z q11EdgeS001G032082P04LogK)) = N3.frac (751436548167) 1099511627776 := root129_rup_cert (751436548167 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082P04LogUp = N3.frac (751436548167) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751436548167 : Int) * 1099511627776 = (751436548167 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G032082P04LogArgument / pow2z q11EdgeS001G032082P04LogK)) = q11EdgeS001G032082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082P04LogY_exact : logCoordinate q11EdgeS001G032082P04LogDown = q11EdgeS001G032082P04LogY := by
  have hBridge1 : q11EdgeS001G032082P04LogDown = N3.frac (375718274083) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((375718274083 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-174037539805 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G032082P04LogDown - (1 : Rat)) = N3.frac (-174037539805) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((375718274083 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (925474087971 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G032082P04LogDown + (1 : Rat)) = N3.frac (925474087971) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-174037539805 : Int) * 549755813888 * (925474087971 : Int) = (-174037539805 : Int) * 549755813888 * (925474087971 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G032082P04LogDown - (1 : Rat)) / (q11EdgeS001G032082P04LogDown + (1 : Rat))) = N3.frac (-174037539805) (925474087971) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G032082P04LogDown = ((q11EdgeS001G032082P04LogDown - (1 : Rat)) / (q11EdgeS001G032082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G032082P04LogDown = N3.frac (-174037539805) (925474087971) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G032082P04LogY = N3.frac (-174037539805) (925474087971) := rfl
  have hInt23 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-174037539805 : Int) * 925474087971 = (-174037539805 : Int) * 925474087971 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G032082P04LogDown = q11EdgeS001G032082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G032082P04LogH0 : Rat := ((35919722456032061749715809587182530390585982510251162123615787413873088874577754659494257088756662200062424942468217171452 : Rat) / 35492236042881488838706600427827602250821938736520772079844901048931195734319389763944380182722517345979181423449020675477)
def q11EdgeS001G032082P04LogH1 : Rat := ((14113555814998403061503208878129910363416735615810024240360482872779308153481295705888383055754159 : Rat) / 41438577060009359327308900996811428233381803412840493625452701823955873419795241841246813503525997)
def q11EdgeS001G032082P04LogH2 : Rat := ((49637846595866429432179204353287723886991432359729921933039358431857290592 : Rat) / 241905816624751058638478818092278060379873552535815118074547265456178258585)
def q11EdgeS001G032082P04LogH3 : Rat := ((8297933660690908453161504483797674479795775874791 : Rat) / 56486904974699407478270099900179209929413375004637)
def q11EdgeS001G032082P04LogH4 : Rat := ((1077125194435076594534164 : Rat) / 9421525162563296715865251)
def q11EdgeS001G032082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082P04LogP1 : Rat := ((30289065261376959438025 : Rat) / 856502287505754246896841)
def q11EdgeS001G032082P04LogP2 : Rat := ((917427474407952496159320318316966123815900625 : Rat) / 733596168502589707510001297404924804278095779281)
def q11EdgeS001G032082P04LogP3 : Rat := ((27788020644922713438739021817448993965844748043972292593159246265625 : Rat) / 628326796427924827632412514525397559428242993599519787206616273912151321)
def q11EdgeS001G032082P04LogP4 : Rat := ((841673170798554332293305121503440583699210565402445320297040845709674345384747579875390625 : Rat) / 538163338441679991263751960997551016017945498868058358772113010700725628828509634301906668876961)
def q11EdgeS001G032082P04LogP5 : Rat := ((25493493599067488300751141500186959683773112915190607425831366376782921749685263174399511088608884174527353515625 : Rat) / 460938130427032322580605200361397431828856347227542494543440273362742801744407659272004937437954770727002356148688580201)
def q11EdgeS001G032082P04LogP6 : Rat := ((772174091362650934905203735273307678048267471560158710931352594228178815844283213089525722376213513733445885421835555404365508056640625 : Rat) / 394794563109378887933371700108322979425312088133111933059344915047767578336314138017874981481894257321612337643671024000718396546113298402045041)
theorem q11EdgeS001G032082P04LogH6_exact : hsum (q11EdgeS001G032082P04LogY ^ 2) 6 0 = q11EdgeS001G032082P04LogH6 := by
  have hBridge1 : q11EdgeS001G032082P04LogY = N3.frac (-174037539805) (925474087971) := rfl
  have hInt2 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174037539805 : Int) * (-174037539805 : Int) * (856502287505754246896841 : Int) = (30289065261376959438025 : Int) * 925474087971 * 925474087971 := rfl
  have hBridge6 : (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) = N3.frac (30289065261376959438025) (856502287505754246896841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P04LogY ^ 2) = (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) := pow_two q11EdgeS001G032082P04LogY
  have hBridge8 : (q11EdgeS001G032082P04LogY ^ 2) = N3.frac (30289065261376959438025) (856502287505754246896841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G032082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G032082P04LogH5_exact : hsum (q11EdgeS001G032082P04LogY ^ 2) 5 1 = q11EdgeS001G032082P04LogH5 := by
  have hBridge1 : q11EdgeS001G032082P04LogY = N3.frac (-174037539805) (925474087971) := rfl
  have hInt2 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174037539805 : Int) * (-174037539805 : Int) * (856502287505754246896841 : Int) = (30289065261376959438025 : Int) * 925474087971 * 925474087971 := rfl
  have hBridge6 : (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) = N3.frac (30289065261376959438025) (856502287505754246896841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P04LogY ^ 2) = (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) := pow_two q11EdgeS001G032082P04LogY
  have hBridge8 : (q11EdgeS001G032082P04LogY ^ 2) = N3.frac (30289065261376959438025) (856502287505754246896841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30289065261376959438025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 856502287505754246896841 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G032082P04LogY ^ 2) * q11EdgeS001G032082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082P04LogY ^ 2) * q11EdgeS001G032082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082P04LogY ^ 2) * q11EdgeS001G032082P04LogH6)) = q11EdgeS001G032082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P04LogY ^ 2) 5 0 q11EdgeS001G032082P04LogH6 q11EdgeS001G032082P04LogH5 q11EdgeS001G032082P04LogH6_exact hBridge32
theorem q11EdgeS001G032082P04LogH4_exact : hsum (q11EdgeS001G032082P04LogY ^ 2) 4 2 = q11EdgeS001G032082P04LogH4 := by
  have hBridge1 : q11EdgeS001G032082P04LogY = N3.frac (-174037539805) (925474087971) := rfl
  have hInt2 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174037539805 : Int) * (-174037539805 : Int) * (856502287505754246896841 : Int) = (30289065261376959438025 : Int) * 925474087971 * 925474087971 := rfl
  have hBridge6 : (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) = N3.frac (30289065261376959438025) (856502287505754246896841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P04LogY ^ 2) = (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) := pow_two q11EdgeS001G032082P04LogY
  have hBridge8 : (q11EdgeS001G032082P04LogY ^ 2) = N3.frac (30289065261376959438025) (856502287505754246896841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P04LogH4 = N3.frac (1077125194435076594534164) (9421525162563296715865251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9421525162563296715865251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30289065261376959438025 : Int) * (1 : Int) * (9421525162563296715865251 : Int) = (30289065261376959438025 : Int) * 856502287505754246896841 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G032082P04LogY ^ 2) * q11EdgeS001G032082P04LogH5) = N3.frac (30289065261376959438025) (9421525162563296715865251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9421525162563296715865251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9421525162563296715865251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9421525162563296715865251 + (30289065261376959438025 : Int) * 9) * (9421525162563296715865251 : Int) = (1077125194435076594534164 : Int) * 9 * 9421525162563296715865251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082P04LogY ^ 2) * q11EdgeS001G032082P04LogH5)) = N3.frac (1077125194435076594534164) (9421525162563296715865251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9421525162563296715865251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9421525162563296715865251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1077125194435076594534164 : Int) * 9421525162563296715865251 = (1077125194435076594534164 : Int) * 9421525162563296715865251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082P04LogY ^ 2) * q11EdgeS001G032082P04LogH5)) = q11EdgeS001G032082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P04LogY ^ 2) 4 1 q11EdgeS001G032082P04LogH5 q11EdgeS001G032082P04LogH4 q11EdgeS001G032082P04LogH5_exact hBridge32
theorem q11EdgeS001G032082P04LogH3_exact : hsum (q11EdgeS001G032082P04LogY ^ 2) 3 3 = q11EdgeS001G032082P04LogH3 := by
  have hBridge1 : q11EdgeS001G032082P04LogY = N3.frac (-174037539805) (925474087971) := rfl
  have hInt2 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174037539805 : Int) * (-174037539805 : Int) * (856502287505754246896841 : Int) = (30289065261376959438025 : Int) * 925474087971 * 925474087971 := rfl
  have hBridge6 : (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) = N3.frac (30289065261376959438025) (856502287505754246896841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P04LogY ^ 2) = (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) := pow_two q11EdgeS001G032082P04LogY
  have hBridge8 : (q11EdgeS001G032082P04LogY ^ 2) = N3.frac (30289065261376959438025) (856502287505754246896841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P04LogH3 = N3.frac (8297933660690908453161504483797674479795775874791) (56486904974699407478270099900179209929413375004637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P04LogH4 = N3.frac (1077125194435076594534164) (9421525162563296715865251) := rfl
  have hInt19 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9421525162563296715865251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8069557853528486782610014271454172847059053572091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30289065261376959438025 : Int) * (1077125194435076594534164 : Int) * (8069557853528486782610014271454172847059053572091 : Int) = (32625115308917381507355744620500233248103186100 : Int) * 856502287505754246896841 * 9421525162563296715865251 := rfl
  have hBridge23 : ((q11EdgeS001G032082P04LogY ^ 2) * q11EdgeS001G032082P04LogH4) = N3.frac (32625115308917381507355744620500233248103186100) (8069557853528486782610014271454172847059053572091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8069557853528486782610014271454172847059053572091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56486904974699407478270099900179209929413375004637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8069557853528486782610014271454172847059053572091 + (32625115308917381507355744620500233248103186100 : Int) * 7) * (56486904974699407478270099900179209929413375004637 : Int) = (8297933660690908453161504483797674479795775874791 : Int) * 7 * 8069557853528486782610014271454172847059053572091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082P04LogY ^ 2) * q11EdgeS001G032082P04LogH4)) = N3.frac (8297933660690908453161504483797674479795775874791) (56486904974699407478270099900179209929413375004637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56486904974699407478270099900179209929413375004637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56486904974699407478270099900179209929413375004637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8297933660690908453161504483797674479795775874791 : Int) * 56486904974699407478270099900179209929413375004637 = (8297933660690908453161504483797674479795775874791 : Int) * 56486904974699407478270099900179209929413375004637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082P04LogY ^ 2) * q11EdgeS001G032082P04LogH4)) = q11EdgeS001G032082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P04LogY ^ 2) 3 2 q11EdgeS001G032082P04LogH4 q11EdgeS001G032082P04LogH3 q11EdgeS001G032082P04LogH4_exact hBridge32
theorem q11EdgeS001G032082P04LogH2_exact : hsum (q11EdgeS001G032082P04LogY ^ 2) 2 4 = q11EdgeS001G032082P04LogH2 := by
  have hBridge1 : q11EdgeS001G032082P04LogY = N3.frac (-174037539805) (925474087971) := rfl
  have hInt2 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174037539805 : Int) * (-174037539805 : Int) * (856502287505754246896841 : Int) = (30289065261376959438025 : Int) * 925474087971 * 925474087971 := rfl
  have hBridge6 : (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) = N3.frac (30289065261376959438025) (856502287505754246896841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P04LogY ^ 2) = (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) := pow_two q11EdgeS001G032082P04LogY
  have hBridge8 : (q11EdgeS001G032082P04LogY ^ 2) = N3.frac (30289065261376959438025) (856502287505754246896841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P04LogH2 = N3.frac (49637846595866429432179204353287723886991432359729921933039358431857290592) (241905816624751058638478818092278060379873552535815118074547265456178258585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P04LogH3 = N3.frac (8297933660690908453161504483797674479795775874791) (56486904974699407478270099900179209929413375004637) := rfl
  have hInt19 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56486904974699407478270099900179209929413375004637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48381163324950211727695763618455612075974710507163023614909453091235651717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30289065261376959438025 : Int) * (8297933660690908453161504483797674479795775874791 : Int) * (48381163324950211727695763618455612075974710507163023614909453091235651717 : Int) = (251336654183243540896688146966422362203344370513379663625981068124327775 : Int) * 856502287505754246896841 * 56486904974699407478270099900179209929413375004637 := rfl
  have hBridge23 : ((q11EdgeS001G032082P04LogY ^ 2) * q11EdgeS001G032082P04LogH3) = N3.frac (251336654183243540896688146966422362203344370513379663625981068124327775) (48381163324950211727695763618455612075974710507163023614909453091235651717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48381163324950211727695763618455612075974710507163023614909453091235651717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (241905816624751058638478818092278060379873552535815118074547265456178258585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48381163324950211727695763618455612075974710507163023614909453091235651717 + (251336654183243540896688146966422362203344370513379663625981068124327775 : Int) * 5) * (241905816624751058638478818092278060379873552535815118074547265456178258585 : Int) = (49637846595866429432179204353287723886991432359729921933039358431857290592 : Int) * 5 * 48381163324950211727695763618455612075974710507163023614909453091235651717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082P04LogY ^ 2) * q11EdgeS001G032082P04LogH3)) = N3.frac (49637846595866429432179204353287723886991432359729921933039358431857290592) (241905816624751058638478818092278060379873552535815118074547265456178258585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (241905816624751058638478818092278060379873552535815118074547265456178258585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (241905816624751058638478818092278060379873552535815118074547265456178258585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49637846595866429432179204353287723886991432359729921933039358431857290592 : Int) * 241905816624751058638478818092278060379873552535815118074547265456178258585 = (49637846595866429432179204353287723886991432359729921933039358431857290592 : Int) * 241905816624751058638478818092278060379873552535815118074547265456178258585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082P04LogY ^ 2) * q11EdgeS001G032082P04LogH3)) = q11EdgeS001G032082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P04LogY ^ 2) 2 3 q11EdgeS001G032082P04LogH3 q11EdgeS001G032082P04LogH2 q11EdgeS001G032082P04LogH3_exact hBridge32
theorem q11EdgeS001G032082P04LogH1_exact : hsum (q11EdgeS001G032082P04LogY ^ 2) 1 5 = q11EdgeS001G032082P04LogH1 := by
  have hBridge1 : q11EdgeS001G032082P04LogY = N3.frac (-174037539805) (925474087971) := rfl
  have hInt2 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174037539805 : Int) * (-174037539805 : Int) * (856502287505754246896841 : Int) = (30289065261376959438025 : Int) * 925474087971 * 925474087971 := rfl
  have hBridge6 : (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) = N3.frac (30289065261376959438025) (856502287505754246896841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P04LogY ^ 2) = (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) := pow_two q11EdgeS001G032082P04LogY
  have hBridge8 : (q11EdgeS001G032082P04LogY ^ 2) = N3.frac (30289065261376959438025) (856502287505754246896841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P04LogH1 = N3.frac (14113555814998403061503208878129910363416735615810024240360482872779308153481295705888383055754159) (41438577060009359327308900996811428233381803412840493625452701823955873419795241841246813503525997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P04LogH2 = N3.frac (49637846595866429432179204353287723886991432359729921933039358431857290592) (241905816624751058638478818092278060379873552535815118074547265456178258585) := rfl
  have hInt19 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (241905816624751058638478818092278060379873552535815118074547265456178258585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41438577060009359327308900996811428233381803412840493625452701823955873419795241841246813503525997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30289065261376959438025 : Int) * (49637846595866429432179204353287723886991432359729921933039358431857290592 : Int) * (41438577060009359327308900996811428233381803412840493625452701823955873419795241841246813503525997 : Int) = (300696794995283285733575212526100952289467811529859698542915598127350346882881758806111887912160 : Int) * 856502287505754246896841 * 241905816624751058638478818092278060379873552535815118074547265456178258585 := rfl
  have hBridge23 : ((q11EdgeS001G032082P04LogY ^ 2) * q11EdgeS001G032082P04LogH2) = N3.frac (300696794995283285733575212526100952289467811529859698542915598127350346882881758806111887912160) (41438577060009359327308900996811428233381803412840493625452701823955873419795241841246813503525997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41438577060009359327308900996811428233381803412840493625452701823955873419795241841246813503525997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41438577060009359327308900996811428233381803412840493625452701823955873419795241841246813503525997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41438577060009359327308900996811428233381803412840493625452701823955873419795241841246813503525997 + (300696794995283285733575212526100952289467811529859698542915598127350346882881758806111887912160 : Int) * 3) * (41438577060009359327308900996811428233381803412840493625452701823955873419795241841246813503525997 : Int) = (14113555814998403061503208878129910363416735615810024240360482872779308153481295705888383055754159 : Int) * 3 * 41438577060009359327308900996811428233381803412840493625452701823955873419795241841246813503525997 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082P04LogY ^ 2) * q11EdgeS001G032082P04LogH2)) = N3.frac (14113555814998403061503208878129910363416735615810024240360482872779308153481295705888383055754159) (41438577060009359327308900996811428233381803412840493625452701823955873419795241841246813503525997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41438577060009359327308900996811428233381803412840493625452701823955873419795241841246813503525997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41438577060009359327308900996811428233381803412840493625452701823955873419795241841246813503525997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14113555814998403061503208878129910363416735615810024240360482872779308153481295705888383055754159 : Int) * 41438577060009359327308900996811428233381803412840493625452701823955873419795241841246813503525997 = (14113555814998403061503208878129910363416735615810024240360482872779308153481295705888383055754159 : Int) * 41438577060009359327308900996811428233381803412840493625452701823955873419795241841246813503525997 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082P04LogY ^ 2) * q11EdgeS001G032082P04LogH2)) = q11EdgeS001G032082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P04LogY ^ 2) 1 4 q11EdgeS001G032082P04LogH2 q11EdgeS001G032082P04LogH1 q11EdgeS001G032082P04LogH2_exact hBridge32
theorem q11EdgeS001G032082P04LogH0_exact : hsum (q11EdgeS001G032082P04LogY ^ 2) 0 6 = q11EdgeS001G032082P04LogH0 := by
  have hBridge1 : q11EdgeS001G032082P04LogY = N3.frac (-174037539805) (925474087971) := rfl
  have hInt2 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174037539805 : Int) * (-174037539805 : Int) * (856502287505754246896841 : Int) = (30289065261376959438025 : Int) * 925474087971 * 925474087971 := rfl
  have hBridge6 : (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) = N3.frac (30289065261376959438025) (856502287505754246896841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P04LogY ^ 2) = (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) := pow_two q11EdgeS001G032082P04LogY
  have hBridge8 : (q11EdgeS001G032082P04LogY ^ 2) = N3.frac (30289065261376959438025) (856502287505754246896841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P04LogH0 = N3.frac (35919722456032061749715809587182530390585982510251162123615787413873088874577754659494257088756662200062424942468217171452) (35492236042881488838706600427827602250821938736520772079844901048931195734319389763944380182722517345979181423449020675477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P04LogH1 = N3.frac (14113555814998403061503208878129910363416735615810024240360482872779308153481295705888383055754159) (41438577060009359327308900996811428233381803412840493625452701823955873419795241841246813503525997) := rfl
  have hInt19 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41438577060009359327308900996811428233381803412840493625452701823955873419795241841246813503525997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35492236042881488838706600427827602250821938736520772079844901048931195734319389763944380182722517345979181423449020675477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30289065261376959438025 : Int) * (14113555814998403061503208878129910363416735615810024240360482872779308153481295705888383055754159 : Int) * (35492236042881488838706600427827602250821938736520772079844901048931195734319389763944380182722517345979181423449020675477 : Int) = (427486413150572911009209159354928139764043773730390043770886364941893140258364895549876906034144854083243519019196495975 : Int) * 856502287505754246896841 * 41438577060009359327308900996811428233381803412840493625452701823955873419795241841246813503525997 := rfl
  have hBridge23 : ((q11EdgeS001G032082P04LogY ^ 2) * q11EdgeS001G032082P04LogH1) = N3.frac (427486413150572911009209159354928139764043773730390043770886364941893140258364895549876906034144854083243519019196495975) (35492236042881488838706600427827602250821938736520772079844901048931195734319389763944380182722517345979181423449020675477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35492236042881488838706600427827602250821938736520772079844901048931195734319389763944380182722517345979181423449020675477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35492236042881488838706600427827602250821938736520772079844901048931195734319389763944380182722517345979181423449020675477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35492236042881488838706600427827602250821938736520772079844901048931195734319389763944380182722517345979181423449020675477 + (427486413150572911009209159354928139764043773730390043770886364941893140258364895549876906034144854083243519019196495975 : Int) * 1) * (35492236042881488838706600427827602250821938736520772079844901048931195734319389763944380182722517345979181423449020675477 : Int) = (35919722456032061749715809587182530390585982510251162123615787413873088874577754659494257088756662200062424942468217171452 : Int) * 1 * 35492236042881488838706600427827602250821938736520772079844901048931195734319389763944380182722517345979181423449020675477 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082P04LogY ^ 2) * q11EdgeS001G032082P04LogH1)) = N3.frac (35919722456032061749715809587182530390585982510251162123615787413873088874577754659494257088756662200062424942468217171452) (35492236042881488838706600427827602250821938736520772079844901048931195734319389763944380182722517345979181423449020675477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35492236042881488838706600427827602250821938736520772079844901048931195734319389763944380182722517345979181423449020675477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35492236042881488838706600427827602250821938736520772079844901048931195734319389763944380182722517345979181423449020675477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35919722456032061749715809587182530390585982510251162123615787413873088874577754659494257088756662200062424942468217171452 : Int) * 35492236042881488838706600427827602250821938736520772079844901048931195734319389763944380182722517345979181423449020675477 = (35919722456032061749715809587182530390585982510251162123615787413873088874577754659494257088756662200062424942468217171452 : Int) * 35492236042881488838706600427827602250821938736520772079844901048931195734319389763944380182722517345979181423449020675477 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082P04LogY ^ 2) * q11EdgeS001G032082P04LogH1)) = q11EdgeS001G032082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P04LogY ^ 2) 0 5 q11EdgeS001G032082P04LogH1 q11EdgeS001G032082P04LogH0 q11EdgeS001G032082P04LogH1_exact hBridge32
theorem q11EdgeS001G032082P04LogP0_exact : (q11EdgeS001G032082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G032082P04LogP0 := by
  have hBridge1 : q11EdgeS001G032082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G032082P04LogP1_exact : (q11EdgeS001G032082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G032082P04LogP1 := by
  have hBridge1 : q11EdgeS001G032082P04LogP1 = N3.frac (30289065261376959438025) (856502287505754246896841) := rfl
  have hBridge2 : q11EdgeS001G032082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082P04LogY = N3.frac (-174037539805) (925474087971) := rfl
  have hInt4 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174037539805 : Int) * (-174037539805 : Int) * (856502287505754246896841 : Int) = (30289065261376959438025 : Int) * 925474087971 * 925474087971 := rfl
  have hBridge8 : (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) = N3.frac (30289065261376959438025) (856502287505754246896841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P04LogY ^ 2) = (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) := pow_two q11EdgeS001G032082P04LogY
  have hBridge10 : (q11EdgeS001G032082P04LogY ^ 2) = N3.frac (30289065261376959438025) (856502287505754246896841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30289065261376959438025 : Int) * (856502287505754246896841 : Int) = (30289065261376959438025 : Int) * 1 * 856502287505754246896841 := rfl
  have hBridge15 : (q11EdgeS001G032082P04LogP0 * (q11EdgeS001G032082P04LogY ^ 2)) = N3.frac (30289065261376959438025) (856502287505754246896841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30289065261376959438025 : Int) * 856502287505754246896841 = (30289065261376959438025 : Int) * 856502287505754246896841 := rfl
  have hBridge19 : (q11EdgeS001G032082P04LogP0 * (q11EdgeS001G032082P04LogY ^ 2)) = q11EdgeS001G032082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P04LogY ^ 2) 0 q11EdgeS001G032082P04LogP0 q11EdgeS001G032082P04LogP1 q11EdgeS001G032082P04LogP0_exact hBridge19
theorem q11EdgeS001G032082P04LogP2_exact : (q11EdgeS001G032082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G032082P04LogP2 := by
  have hBridge1 : q11EdgeS001G032082P04LogP2 = N3.frac (917427474407952496159320318316966123815900625) (733596168502589707510001297404924804278095779281) := rfl
  have hBridge2 : q11EdgeS001G032082P04LogP1 = N3.frac (30289065261376959438025) (856502287505754246896841) := rfl
  have hBridge3 : q11EdgeS001G032082P04LogY = N3.frac (-174037539805) (925474087971) := rfl
  have hInt4 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174037539805 : Int) * (-174037539805 : Int) * (856502287505754246896841 : Int) = (30289065261376959438025 : Int) * 925474087971 * 925474087971 := rfl
  have hBridge8 : (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) = N3.frac (30289065261376959438025) (856502287505754246896841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P04LogY ^ 2) = (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) := pow_two q11EdgeS001G032082P04LogY
  have hBridge10 : (q11EdgeS001G032082P04LogY ^ 2) = N3.frac (30289065261376959438025) (856502287505754246896841) := hBridge9.trans hBridge8
  have hInt11 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (733596168502589707510001297404924804278095779281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30289065261376959438025 : Int) * (30289065261376959438025 : Int) * (733596168502589707510001297404924804278095779281 : Int) = (917427474407952496159320318316966123815900625 : Int) * 856502287505754246896841 * 856502287505754246896841 := rfl
  have hBridge15 : (q11EdgeS001G032082P04LogP1 * (q11EdgeS001G032082P04LogY ^ 2)) = N3.frac (917427474407952496159320318316966123815900625) (733596168502589707510001297404924804278095779281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (733596168502589707510001297404924804278095779281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (733596168502589707510001297404924804278095779281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (917427474407952496159320318316966123815900625 : Int) * 733596168502589707510001297404924804278095779281 = (917427474407952496159320318316966123815900625 : Int) * 733596168502589707510001297404924804278095779281 := rfl
  have hBridge19 : (q11EdgeS001G032082P04LogP1 * (q11EdgeS001G032082P04LogY ^ 2)) = q11EdgeS001G032082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P04LogY ^ 2) 1 q11EdgeS001G032082P04LogP1 q11EdgeS001G032082P04LogP2 q11EdgeS001G032082P04LogP1_exact hBridge19
theorem q11EdgeS001G032082P04LogP3_exact : (q11EdgeS001G032082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G032082P04LogP3 := by
  have hBridge1 : q11EdgeS001G032082P04LogP3 = N3.frac (27788020644922713438739021817448993965844748043972292593159246265625) (628326796427924827632412514525397559428242993599519787206616273912151321) := rfl
  have hBridge2 : q11EdgeS001G032082P04LogP2 = N3.frac (917427474407952496159320318316966123815900625) (733596168502589707510001297404924804278095779281) := rfl
  have hBridge3 : q11EdgeS001G032082P04LogY = N3.frac (-174037539805) (925474087971) := rfl
  have hInt4 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174037539805 : Int) * (-174037539805 : Int) * (856502287505754246896841 : Int) = (30289065261376959438025 : Int) * 925474087971 * 925474087971 := rfl
  have hBridge8 : (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) = N3.frac (30289065261376959438025) (856502287505754246896841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P04LogY ^ 2) = (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) := pow_two q11EdgeS001G032082P04LogY
  have hBridge10 : (q11EdgeS001G032082P04LogY ^ 2) = N3.frac (30289065261376959438025) (856502287505754246896841) := hBridge9.trans hBridge8
  have hInt11 : (733596168502589707510001297404924804278095779281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (628326796427924827632412514525397559428242993599519787206616273912151321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (917427474407952496159320318316966123815900625 : Int) * (30289065261376959438025 : Int) * (628326796427924827632412514525397559428242993599519787206616273912151321 : Int) = (27788020644922713438739021817448993965844748043972292593159246265625 : Int) * 733596168502589707510001297404924804278095779281 * 856502287505754246896841 := rfl
  have hBridge15 : (q11EdgeS001G032082P04LogP2 * (q11EdgeS001G032082P04LogY ^ 2)) = N3.frac (27788020644922713438739021817448993965844748043972292593159246265625) (628326796427924827632412514525397559428242993599519787206616273912151321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (628326796427924827632412514525397559428242993599519787206616273912151321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (628326796427924827632412514525397559428242993599519787206616273912151321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27788020644922713438739021817448993965844748043972292593159246265625 : Int) * 628326796427924827632412514525397559428242993599519787206616273912151321 = (27788020644922713438739021817448993965844748043972292593159246265625 : Int) * 628326796427924827632412514525397559428242993599519787206616273912151321 := rfl
  have hBridge19 : (q11EdgeS001G032082P04LogP2 * (q11EdgeS001G032082P04LogY ^ 2)) = q11EdgeS001G032082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P04LogY ^ 2) 2 q11EdgeS001G032082P04LogP2 q11EdgeS001G032082P04LogP3 q11EdgeS001G032082P04LogP2_exact hBridge19
theorem q11EdgeS001G032082P04LogP4_exact : (q11EdgeS001G032082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G032082P04LogP4 := by
  have hBridge1 : q11EdgeS001G032082P04LogP4 = N3.frac (841673170798554332293305121503440583699210565402445320297040845709674345384747579875390625) (538163338441679991263751960997551016017945498868058358772113010700725628828509634301906668876961) := rfl
  have hBridge2 : q11EdgeS001G032082P04LogP3 = N3.frac (27788020644922713438739021817448993965844748043972292593159246265625) (628326796427924827632412514525397559428242993599519787206616273912151321) := rfl
  have hBridge3 : q11EdgeS001G032082P04LogY = N3.frac (-174037539805) (925474087971) := rfl
  have hInt4 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174037539805 : Int) * (-174037539805 : Int) * (856502287505754246896841 : Int) = (30289065261376959438025 : Int) * 925474087971 * 925474087971 := rfl
  have hBridge8 : (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) = N3.frac (30289065261376959438025) (856502287505754246896841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P04LogY ^ 2) = (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) := pow_two q11EdgeS001G032082P04LogY
  have hBridge10 : (q11EdgeS001G032082P04LogY ^ 2) = N3.frac (30289065261376959438025) (856502287505754246896841) := hBridge9.trans hBridge8
  have hInt11 : (628326796427924827632412514525397559428242993599519787206616273912151321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (538163338441679991263751960997551016017945498868058358772113010700725628828509634301906668876961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27788020644922713438739021817448993965844748043972292593159246265625 : Int) * (30289065261376959438025 : Int) * (538163338441679991263751960997551016017945498868058358772113010700725628828509634301906668876961 : Int) = (841673170798554332293305121503440583699210565402445320297040845709674345384747579875390625 : Int) * 628326796427924827632412514525397559428242993599519787206616273912151321 * 856502287505754246896841 := rfl
  have hBridge15 : (q11EdgeS001G032082P04LogP3 * (q11EdgeS001G032082P04LogY ^ 2)) = N3.frac (841673170798554332293305121503440583699210565402445320297040845709674345384747579875390625) (538163338441679991263751960997551016017945498868058358772113010700725628828509634301906668876961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (538163338441679991263751960997551016017945498868058358772113010700725628828509634301906668876961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (538163338441679991263751960997551016017945498868058358772113010700725628828509634301906668876961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (841673170798554332293305121503440583699210565402445320297040845709674345384747579875390625 : Int) * 538163338441679991263751960997551016017945498868058358772113010700725628828509634301906668876961 = (841673170798554332293305121503440583699210565402445320297040845709674345384747579875390625 : Int) * 538163338441679991263751960997551016017945498868058358772113010700725628828509634301906668876961 := rfl
  have hBridge19 : (q11EdgeS001G032082P04LogP3 * (q11EdgeS001G032082P04LogY ^ 2)) = q11EdgeS001G032082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P04LogY ^ 2) 3 q11EdgeS001G032082P04LogP3 q11EdgeS001G032082P04LogP4 q11EdgeS001G032082P04LogP3_exact hBridge19
theorem q11EdgeS001G032082P04LogP5_exact : (q11EdgeS001G032082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G032082P04LogP5 := by
  have hBridge1 : q11EdgeS001G032082P04LogP5 = N3.frac (25493493599067488300751141500186959683773112915190607425831366376782921749685263174399511088608884174527353515625) (460938130427032322580605200361397431828856347227542494543440273362742801744407659272004937437954770727002356148688580201) := rfl
  have hBridge2 : q11EdgeS001G032082P04LogP4 = N3.frac (841673170798554332293305121503440583699210565402445320297040845709674345384747579875390625) (538163338441679991263751960997551016017945498868058358772113010700725628828509634301906668876961) := rfl
  have hBridge3 : q11EdgeS001G032082P04LogY = N3.frac (-174037539805) (925474087971) := rfl
  have hInt4 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174037539805 : Int) * (-174037539805 : Int) * (856502287505754246896841 : Int) = (30289065261376959438025 : Int) * 925474087971 * 925474087971 := rfl
  have hBridge8 : (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) = N3.frac (30289065261376959438025) (856502287505754246896841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P04LogY ^ 2) = (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) := pow_two q11EdgeS001G032082P04LogY
  have hBridge10 : (q11EdgeS001G032082P04LogY ^ 2) = N3.frac (30289065261376959438025) (856502287505754246896841) := hBridge9.trans hBridge8
  have hInt11 : (538163338441679991263751960997551016017945498868058358772113010700725628828509634301906668876961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (460938130427032322580605200361397431828856347227542494543440273362742801744407659272004937437954770727002356148688580201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (841673170798554332293305121503440583699210565402445320297040845709674345384747579875390625 : Int) * (30289065261376959438025 : Int) * (460938130427032322580605200361397431828856347227542494543440273362742801744407659272004937437954770727002356148688580201 : Int) = (25493493599067488300751141500186959683773112915190607425831366376782921749685263174399511088608884174527353515625 : Int) * 538163338441679991263751960997551016017945498868058358772113010700725628828509634301906668876961 * 856502287505754246896841 := rfl
  have hBridge15 : (q11EdgeS001G032082P04LogP4 * (q11EdgeS001G032082P04LogY ^ 2)) = N3.frac (25493493599067488300751141500186959683773112915190607425831366376782921749685263174399511088608884174527353515625) (460938130427032322580605200361397431828856347227542494543440273362742801744407659272004937437954770727002356148688580201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (460938130427032322580605200361397431828856347227542494543440273362742801744407659272004937437954770727002356148688580201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (460938130427032322580605200361397431828856347227542494543440273362742801744407659272004937437954770727002356148688580201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25493493599067488300751141500186959683773112915190607425831366376782921749685263174399511088608884174527353515625 : Int) * 460938130427032322580605200361397431828856347227542494543440273362742801744407659272004937437954770727002356148688580201 = (25493493599067488300751141500186959683773112915190607425831366376782921749685263174399511088608884174527353515625 : Int) * 460938130427032322580605200361397431828856347227542494543440273362742801744407659272004937437954770727002356148688580201 := rfl
  have hBridge19 : (q11EdgeS001G032082P04LogP4 * (q11EdgeS001G032082P04LogY ^ 2)) = q11EdgeS001G032082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P04LogY ^ 2) 4 q11EdgeS001G032082P04LogP4 q11EdgeS001G032082P04LogP5 q11EdgeS001G032082P04LogP4_exact hBridge19
theorem q11EdgeS001G032082P04LogP6_exact : (q11EdgeS001G032082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G032082P04LogP6 := by
  have hBridge1 : q11EdgeS001G032082P04LogP6 = N3.frac (772174091362650934905203735273307678048267471560158710931352594228178815844283213089525722376213513733445885421835555404365508056640625) (394794563109378887933371700108322979425312088133111933059344915047767578336314138017874981481894257321612337643671024000718396546113298402045041) := rfl
  have hBridge2 : q11EdgeS001G032082P04LogP5 = N3.frac (25493493599067488300751141500186959683773112915190607425831366376782921749685263174399511088608884174527353515625) (460938130427032322580605200361397431828856347227542494543440273362742801744407659272004937437954770727002356148688580201) := rfl
  have hBridge3 : q11EdgeS001G032082P04LogY = N3.frac (-174037539805) (925474087971) := rfl
  have hInt4 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174037539805 : Int) * (-174037539805 : Int) * (856502287505754246896841 : Int) = (30289065261376959438025 : Int) * 925474087971 * 925474087971 := rfl
  have hBridge8 : (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) = N3.frac (30289065261376959438025) (856502287505754246896841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P04LogY ^ 2) = (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) := pow_two q11EdgeS001G032082P04LogY
  have hBridge10 : (q11EdgeS001G032082P04LogY ^ 2) = N3.frac (30289065261376959438025) (856502287505754246896841) := hBridge9.trans hBridge8
  have hInt11 : (460938130427032322580605200361397431828856347227542494543440273362742801744407659272004937437954770727002356148688580201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (394794563109378887933371700108322979425312088133111933059344915047767578336314138017874981481894257321612337643671024000718396546113298402045041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25493493599067488300751141500186959683773112915190607425831366376782921749685263174399511088608884174527353515625 : Int) * (30289065261376959438025 : Int) * (394794563109378887933371700108322979425312088133111933059344915047767578336314138017874981481894257321612337643671024000718396546113298402045041 : Int) = (772174091362650934905203735273307678048267471560158710931352594228178815844283213089525722376213513733445885421835555404365508056640625 : Int) * 460938130427032322580605200361397431828856347227542494543440273362742801744407659272004937437954770727002356148688580201 * 856502287505754246896841 := rfl
  have hBridge15 : (q11EdgeS001G032082P04LogP5 * (q11EdgeS001G032082P04LogY ^ 2)) = N3.frac (772174091362650934905203735273307678048267471560158710931352594228178815844283213089525722376213513733445885421835555404365508056640625) (394794563109378887933371700108322979425312088133111933059344915047767578336314138017874981481894257321612337643671024000718396546113298402045041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (394794563109378887933371700108322979425312088133111933059344915047767578336314138017874981481894257321612337643671024000718396546113298402045041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (394794563109378887933371700108322979425312088133111933059344915047767578336314138017874981481894257321612337643671024000718396546113298402045041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (772174091362650934905203735273307678048267471560158710931352594228178815844283213089525722376213513733445885421835555404365508056640625 : Int) * 394794563109378887933371700108322979425312088133111933059344915047767578336314138017874981481894257321612337643671024000718396546113298402045041 = (772174091362650934905203735273307678048267471560158710931352594228178815844283213089525722376213513733445885421835555404365508056640625 : Int) * 394794563109378887933371700108322979425312088133111933059344915047767578336314138017874981481894257321612337643671024000718396546113298402045041 := rfl
  have hBridge19 : (q11EdgeS001G032082P04LogP5 * (q11EdgeS001G032082P04LogY ^ 2)) = q11EdgeS001G032082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P04LogY ^ 2) 5 q11EdgeS001G032082P04LogP5 q11EdgeS001G032082P04LogP6 q11EdgeS001G032082P04LogP5_exact hBridge19
def q11EdgeS001G032082P04LogPositive : QI := ⟨((276433646357 : Rat) / 274877906944), ((276433646777 : Rat) / 274877906944)⟩
theorem q11EdgeS001G032082P04LogPositive_exact : logPos q11EdgeS001G032082P04LogArgument q11EdgeS001G032082P04LogK = q11EdgeS001G032082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G032082P04LogArgument q11EdgeS001G032082P04LogK q11EdgeS001G032082P04LogDown q11EdgeS001G032082P04LogUp q11EdgeS001G032082P04LogY q11EdgeS001G032082P04LogH0 q11EdgeS001G032082P04LogP6 q11EdgeS001G032082P04LogPositive
    q11EdgeS001G032082P04LogDown_exact q11EdgeS001G032082P04LogUp_exact q11EdgeS001G032082P04LogY_exact q11EdgeS001G032082P04LogH0_exact q11EdgeS001G032082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P04LogDown = N3.frac (375718274083) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G032082P04LogUp = N3.frac (751436548167) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G032082P04LogY = N3.frac (-174037539805) (925474087971) := rfl
  have hBridge7 : q11EdgeS001G032082P04LogH0 = N3.frac (35919722456032061749715809587182530390585982510251162123615787413873088874577754659494257088756662200062424942468217171452) (35492236042881488838706600427827602250821938736520772079844901048931195734319389763944380182722517345979181423449020675477) := rfl
  have hBridge8 : q11EdgeS001G032082P04LogP6 = N3.frac (772174091362650934905203735273307678048267471560158710931352594228178815844283213089525722376213513733445885421835555404365508056640625) (394794563109378887933371700108322979425312088133111933059344915047767578336314138017874981481894257321612337643671024000718396546113298402045041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (375718274083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 375718274082 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G032082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (925474087971 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 925474087970 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-174037539805 : Int) * 1 < (0 : Int) * 925474087971 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174037539804 rfl
  have hBridge16 : q11EdgeS001G032082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G032082P04LogY) = N3.frac (174037539805) (925474087971) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-174037539805) (925474087971))
  have hInt18 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (35492236042881488838706600427827602250821938736520772079844901048931195734319389763944380182722517345979181423449020675477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32847144781837199929840606954201668601899180537299597610291220589394339616549722866207698229176008072535310391819627962850198940387167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-174037539805 : Int) * (35919722456032061749715809587182530390585982510251162123615787413873088874577754659494257088756662200062424942468217171452 : Int) * (32847144781837199929840606954201668601899180537299597610291220589394339616549722866207698229176008072535310391819627962850198940387167 : Int) = (-6251380126726232309122383158467080250652230128402870448636290932568355714227628629119255989253391015602303154409637180923961959646860 : Int) * 925474087971 * 35492236042881488838706600427827602250821938736520772079844901048931195734319389763944380182722517345979181423449020675477 := rfl
  have hBridge22 : (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogH0) = N3.frac (-6251380126726232309122383158467080250652230128402870448636290932568355714227628629119255989253391015602303154409637180923961959646860) (32847144781837199929840606954201668601899180537299597610291220589394339616549722866207698229176008072535310391819627962850198940387167) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (32847144781837199929840606954201668601899180537299597610291220589394339616549722866207698229176008072535310391819627962850198940387167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32847144781837199929840606954201668601899180537299597610291220589394339616549722866207698229176008072535310391819627962850198940387167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6251380126726232309122383158467080250652230128402870448636290932568355714227628629119255989253391015602303154409637180923961959646860 : Int) * (32847144781837199929840606954201668601899180537299597610291220589394339616549722866207698229176008072535310391819627962850198940387167 : Int) = (-12502760253452464618244766316934160501304460256805740897272581865136711428455257258238511978506782031204606308819274361847923919293720 : Int) * 1 * 32847144781837199929840606954201668601899180537299597610291220589394339616549722866207698229176008072535310391819627962850198940387167 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogH0)) = N3.frac (-12502760253452464618244766316934160501304460256805740897272581865136711428455257258238511978506782031204606308819274361847923919293720) (32847144781837199929840606954201668601899180537299597610291220589394339616549722866207698229176008072535310391819627962850198940387167) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (394794563109378887933371700108322979425312088133111933059344915047767578336314138017874981481894257321612337643671024000718396546113298402045041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (365372138229561828226419391172691931289942102477033338294154039072549173460383624391845866182454601844181567407997752117424509692315721283467206000738301811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (174037539805 : Int) * (772174091362650934905203735273307678048267471560158710931352594228178815844283213089525722376213513733445885421835555404365508056640625 : Int) * (365372138229561828226419391172691931289942102477033338294154039072549173460383624391845866182454601844181567407997752117424509692315721283467206000738301811 : Int) = (134387279161917068773884858979262967572337474792937827105832765740476683915157204379761629936621638581563502443916174689851544979176640968017578125 : Int) * 925474087971 * 394794563109378887933371700108322979425312088133111933059344915047767578336314138017874981481894257321612337643671024000718396546113298402045041 := rfl
  have hBridge32 : ((-q11EdgeS001G032082P04LogY) * q11EdgeS001G032082P04LogP6) = N3.frac (134387279161917068773884858979262967572337474792937827105832765740476683915157204379761629936621638581563502443916174689851544979176640968017578125) (365372138229561828226419391172691931289942102477033338294154039072549173460383624391845866182454601844181567407997752117424509692315721283467206000738301811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (925474087971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-174037539805 : Int) * (-174037539805 : Int) * (856502287505754246896841 : Int) = (30289065261376959438025 : Int) * 925474087971 * 925474087971 := rfl
  have hBridge37 : (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) = N3.frac (30289065261376959438025) (856502287505754246896841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G032082P04LogY ^ 2) = (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogY) := pow_two q11EdgeS001G032082P04LogY
  have hBridge39 : (q11EdgeS001G032082P04LogY ^ 2) = N3.frac (30289065261376959438025) (856502287505754246896841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 856502287505754246896841 - (30289065261376959438025 : Int) * 1) * (856502287505754246896841 : Int) = (826213222244377287458816 : Int) * 1 * 856502287505754246896841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G032082P04LogY ^ 2)) = N3.frac (826213222244377287458816) (856502287505754246896841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (365372138229561828226419391172691931289942102477033338294154039072549173460383624391845866182454601844181567407997752117424509692315721283467206000738301811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (856502287505754246896841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (352451238074406443844729340166506774626782366428392068693242365052890133868440226066092625653036142247403855539860713598596205422364285745288850365046849536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (826213222244377287458816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (134387279161917068773884858979262967572337474792937827105832765740476683915157204379761629936621638581563502443916174689851544979176640968017578125 : Int) * 856502287505754246896841 * (352451238074406443844729340166506774626782366428392068693242365052890133868440226066092625653036142247403855539860713598596205422364285745288850365046849536 : Int) = (134387279161917068773884858979262967572337474792937827105832765740476683915157204379761629936621638581563502443916174689851544979176640968017578125 : Int) * 365372138229561828226419391172691931289942102477033338294154039072549173460383624391845866182454601844181567407997752117424509692315721283467206000738301811 * (826213222244377287458816 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G032082P04LogY) * q11EdgeS001G032082P04LogP6) / ((1 : Rat) - (q11EdgeS001G032082P04LogY ^ 2))) = N3.frac (134387279161917068773884858979262967572337474792937827105832765740476683915157204379761629936621638581563502443916174689851544979176640968017578125) (352451238074406443844729340166506774626782366428392068693242365052890133868440226066092625653036142247403855539860713598596205422364285745288850365046849536) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (352451238074406443844729340166506774626782366428392068693242365052890133868440226066092625653036142247403855539860713598596205422364285745288850365046849536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (176225619037203221922364670083253387313391183214196034346621182526445066934220113033046312826518071123701927769930356799298102711182142872644425182523424768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (134387279161917068773884858979262967572337474792937827105832765740476683915157204379761629936621638581563502443916174689851544979176640968017578125 : Int) * (176225619037203221922364670083253387313391183214196034346621182526445066934220113033046312826518071123701927769930356799298102711182142872644425182523424768 : Int) = (134387279161917068773884858979262967572337474792937827105832765740476683915157204379761629936621638581563502443916174689851544979176640968017578125 : Int) * 1 * 352451238074406443844729340166506774626782366428392068693242365052890133868440226066092625653036142247403855539860713598596205422364285745288850365046849536 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G032082P04LogY) * q11EdgeS001G032082P04LogP6) / ((1 : Rat) - (q11EdgeS001G032082P04LogY ^ 2)))) = N3.frac (134387279161917068773884858979262967572337474792937827105832765740476683915157204379761629936621638581563502443916174689851544979176640968017578125) (176225619037203221922364670083253387313391183214196034346621182526445066934220113033046312826518071123701927769930356799298102711182142872644425182523424768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G032082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G032082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G032082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G032082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((751436548167 : Int) * 549755813888 - (375718274083 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G032082P04LogUp - q11EdgeS001G032082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (751436548166 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (375718274083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (751436548166 : Int) = (1 : Int) * 1099511627776 * (375718274083 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G032082P04LogUp - q11EdgeS001G032082P04LogDown) / q11EdgeS001G032082P04LogDown) = N3.frac (1) (751436548166) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (32847144781837199929840606954201668601899180537299597610291220589394339616549722866207698229176008072535310391819627962850198940387167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (176225619037203221922364670083253387313391183214196034346621182526445066934220113033046312826518071123701927769930356799298102711182142872644425182523424768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13569372665864648088022079596410510823131121107493094644689831054536270153934948703544566087641891476525048438284637473545953908761025001193620739054303707136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-12502760253452464618244766316934160501304460256805740897272581865136711428455257258238511978506782031204606308819274361847923919293720 : Int) * 176225619037203221922364670083253387313391183214196034346621182526445066934220113033046312826518071123701927769930356799298102711182142872644425182523424768 - (134387279161917068773884858979262967572337474792937827105832765740476683915157204379761629936621638581563502443916174689851544979176640968017578125 : Int) * 32847144781837199929840606954201668601899180537299597610291220589394339616549722866207698229176008072535310391819627962850198940387167) * (13569372665864648088022079596410510823131121107493094644689831054536270153934948703544566087641891476525048438284637473545953908761025001193620739054303707136 : Int) = (-5164972928324764521751424544923853446610166660644098738034596866519309907516088124562346130572243705756722738514288899324484543825973215972033009883507233385 : Int) * 32847144781837199929840606954201668601899180537299597610291220589394339616549722866207698229176008072535310391819627962850198940387167 * 176225619037203221922364670083253387313391183214196034346621182526445066934220113033046312826518071123701927769930356799298102711182142872644425182523424768 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082P04LogY) * q11EdgeS001G032082P04LogP6) / ((1 : Rat) - (q11EdgeS001G032082P04LogY ^ 2))))) = N3.frac (-5164972928324764521751424544923853446610166660644098738034596866519309907516088124562346130572243705756722738514288899324484543825973215972033009883507233385) (13569372665864648088022079596410510823131121107493094644689831054536270153934948703544566087641891476525048438284637473545953908761025001193620739054303707136) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G032082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13569372665864648088022079596410510823131121107493094644689831054536270153934948703544566087641891476525048438284637473545953908761025001193620739054303707136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6470381100590061229716338918881659900250969461199328729958453681247840001075243331692011874981828439962887019293135391972519831066620350453195924307968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5164972928324764521751424544923853446610166660644098738034596866519309907516088124562346130572243705756722738514288899324484543825973215972033009883507233385 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 13569372665864648088022079596410510823131121107493094644689831054536270153934948703544566087641891476525048438284637473545953908761025001193620739054303707136) * (6470381100590061229716338918881659900250969461199328729958453681247840001075243331692011874981828439962887019293135391972519831066620350453195924307968000000000000000000000 : Int) = (6507001820706260108004900460257432734725587845787476561279182944183635746942423560924154276449940811667114465539178173231758345791871527777148318983733772114443380105741187 : Int) * 13569372665864648088022079596410510823131121107493094644689831054536270153934948703544566087641891476525048438284637473545953908761025001193620739054303707136 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082P04LogY) * q11EdgeS001G032082P04LogP6) / ((1 : Rat) - (q11EdgeS001G032082P04LogY ^ 2))))) + ((q11EdgeS001G032082P04LogK : Rat) * L2.lo)) = N3.frac (6507001820706260108004900460257432734725587845787476561279182944183635746942423560924154276449940811667114465539178173231758345791871527777148318983733772114443380105741187) (6470381100590061229716338918881659900250969461199328729958453681247840001075243331692011874981828439962887019293135391972519831066620350453195924307968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (32847144781837199929840606954201668601899180537299597610291220589394339616549722866207698229176008072535310391819627962850198940387167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (176225619037203221922364670083253387313391183214196034346621182526445066934220113033046312826518071123701927769930356799298102711182142872644425182523424768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4523124221954882696007359865470170274377040369164364881563277018178756717978316234514855362547297158841682812761545824515317969587008333731206913018101235712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-12502760253452464618244766316934160501304460256805740897272581865136711428455257258238511978506782031204606308819274361847923919293720 : Int) * 176225619037203221922364670083253387313391183214196034346621182526445066934220113033046312826518071123701927769930356799298102711182142872644425182523424768 + (134387279161917068773884858979262967572337474792937827105832765740476683915157204379761629936621638581563502443916174689851544979176640968017578125 : Int) * 32847144781837199929840606954201668601899180537299597610291220589394339616549722866207698229176008072535310391819627962850198940387167) * (4523124221954882696007359865470170274377040369164364881563277018178756717978316234514855362547297158841682812761545824515317969587008333731206913018101235712 : Int) = (-1721657635876374510272065317915195054601223218168042539974057164073687994494226267209378885362984231838996798984503174320464547196278429726276766936266734045 : Int) * 32847144781837199929840606954201668601899180537299597610291220589394339616549722866207698229176008072535310391819627962850198940387167 * 176225619037203221922364670083253387313391183214196034346621182526445066934220113033046312826518071123701927769930356799298102711182142872644425182523424768 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P04LogY) * q11EdgeS001G032082P04LogP6) / ((1 : Rat) - (q11EdgeS001G032082P04LogY ^ 2))))) = N3.frac (-1721657635876374510272065317915195054601223218168042539974057164073687994494226267209378885362984231838996798984503174320464547196278429726276766936266734045) (4523124221954882696007359865470170274377040369164364881563277018178756717978316234514855362547297158841682812761545824515317969587008333731206913018101235712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4523124221954882696007359865470170274377040369164364881563277018178756717978316234514855362547297158841682812761545824515317969587008333731206913018101235712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (751436548166 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4523124221954882696007359865470170274377040369164364881563277018178756717978316234514855362547297158841682812761545824515317969587008333731206913018101235712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1721657635876374510272065317915195054601223218168042539974057164073687994494226267209378885362984231838996798984503174320464547196278429726276766936266734045 : Int) * 751436548166 + (1 : Int) * 4523124221954882696007359865470170274377040369164364881563277018178756717978316234514855362547297158841682812761545824515317969587008333731206913018101235712) * (4523124221954882696007359865470170274377040369164364881563277018178756717978316234514855362547297158841682812761545824515317969587008333731206913018101235712 : Int) = (-1721657635870355207334253357232746888143150201146867626954456034265041144554285124463753360453406612748319548095996671752440045946941738210711679540294875613 : Int) * 4523124221954882696007359865470170274377040369164364881563277018178756717978316234514855362547297158841682812761545824515317969587008333731206913018101235712 * 751436548166 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P04LogY) * q11EdgeS001G032082P04LogP6) / ((1 : Rat) - (q11EdgeS001G032082P04LogY ^ 2))))) + ((q11EdgeS001G032082P04LogUp - q11EdgeS001G032082P04LogDown) / q11EdgeS001G032082P04LogDown)) = N3.frac (-1721657635870355207334253357232746888143150201146867626954456034265041144554285124463753360453406612748319548095996671752440045946941738210711679540294875613) (4523124221954882696007359865470170274377040369164364881563277018178756717978316234514855362547297158841682812761545824515317969587008333731206913018101235712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G032082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4523124221954882696007359865470170274377040369164364881563277018178756717978316234514855362547297158841682812761545824515317969587008333731206913018101235712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2156793700196687076572112972960553300083656487066442909986151227082613333691747777230670624993942813320962339764378463990839943688873450151065308102656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1721657635870355207334253357232746888143150201146867626954456034265041144554285124463753360453406612748319548095996671752440045946941738210711679540294875613 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4523124221954882696007359865470170274377040369164364881563277018178756717978316234514855362547297158841682812761545824515317969587008333731206913018101235712) * (2156793700196687076572112972960553300083656487066442909986151227082613333691747777230670624993942813320962339764378463990839943688873450151065308102656000000000000000000000 : Int) = (2169000610194440475749730464392842873390832935709192740799149207385344940362677553323009900837809250829722986544927160162853079041772243898374562348289474520005608392337791 : Int) * 4523124221954882696007359865470170274377040369164364881563277018178756717978316234514855362547297158841682812761545824515317969587008333731206913018101235712 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P04LogY) * q11EdgeS001G032082P04LogP6) / ((1 : Rat) - (q11EdgeS001G032082P04LogY ^ 2))))) + ((q11EdgeS001G032082P04LogUp - q11EdgeS001G032082P04LogDown) / q11EdgeS001G032082P04LogDown)) + ((q11EdgeS001G032082P04LogK : Rat) * L2.hi)) = N3.frac (2169000610194440475749730464392842873390832935709192740799149207385344940362677553323009900837809250829722986544927160162853079041772243898374562348289474520005608392337791) (2156793700196687076572112972960553300083656487066442909986151227082613333691747777230670624993942813320962339764378463990839943688873450151065308102656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6470381100590061229716338918881659900250969461199328729958453681247840001075243331692011874981828439962887019293135391972519831066620350453195924307968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1105734585428 : Int) * 6470381100590061229716338918881659900250969461199328729958453681247840001075243331692011874981828439962887019293135391972519831066620350453195924307968000000000000000000000 ≤ (6507001820706260108004900460257432734725587845787476561279182944183635746942423560924154276449940811667114465539178173231758345791871527777148318983733772114443380105741187 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4018033288189784334947530964460742665941333555020906844124670273116484819482931013340889319180812269800350502332234707335694958287679898856937566685974220250987521336410112 rfl
  have hInt115 : (6507001820706260108004900460257432734725587845787476561279182944183635746942423560924154276449940811667114465539178173231758345791871527777148318983733772114443380105741187 : Int) * 1099511627776 < ((1105734585428 : Int)+1) * 6470381100590061229716338918881659900250969461199328729958453681247840001075243331692011874981828439962887019293135391972519831066620350453195924307968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2452347812400276894768807954420917234309635906178421885833783408131355181592312318351122555801016170162536516960900684636824872778940451596258357621993779749012478663589887 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082P04LogY) * q11EdgeS001G032082P04LogP6) / ((1 : Rat) - (q11EdgeS001G032082P04LogY ^ 2))))) + ((q11EdgeS001G032082P04LogK : Rat) * L2.lo))) = N3.frac (1105734585428) 1099511627776 := root129_rdn_cert (1105734585428 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2156793700196687076572112972960553300083656487066442909986151227082613333691747777230670624993942813320962339764378463990839943688873450151065308102656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1105734587108 : Int)-1) * 2156793700196687076572112972960553300083656487066442909986151227082613333691747777230670624993942813320962339764378463990839943688873450151065308102656000000000000000000000 < (2169000610194440475749730464392842873390832935709192740799149207385344940362677553323009900837809250829722986544927160162853079041772243898374562348289474520005608392337791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63978054377765830735416579887623492851930654270897921905965557235699982659054561553004482155527311915339478617377620612975315795153737037287448682850760108531028450082815 rfl
  have hInt119 : (2169000610194440475749730464392842873390832935709192740799149207385344940362677553323009900837809250829722986544927160162853079041772243898374562348289474520005608392337791 : Int) * 1099511627776 ≤ (1105734587108 : Int) * 2156793700196687076572112972960553300083656487066442909986151227082613333691747777230670624993942813320962339764378463990839943688873450151065308102656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2092815645818921245836696393072929807231725832795544988080185669846913351032693215677666142838415501405622861147000843377864627893719713113777859419805239891468971549917184 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P04LogY) * q11EdgeS001G032082P04LogP6) / ((1 : Rat) - (q11EdgeS001G032082P04LogY ^ 2))))) + ((q11EdgeS001G032082P04LogUp - q11EdgeS001G032082P04LogDown) / q11EdgeS001G032082P04LogDown)) + ((q11EdgeS001G032082P04LogK : Rat) * L2.hi))) = N3.frac (1105734587108) 1099511627776 := root129_rup_cert (1105734587108 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G032082P04LogPositive.lo = N3.frac (276433646357) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G032082P04LogPositive.hi = N3.frac (276433646777) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1105734585428 : Int) * 274877906944 = (276433646357 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082P04LogY) * q11EdgeS001G032082P04LogP6) / ((1 : Rat) - (q11EdgeS001G032082P04LogY ^ 2))))) + ((q11EdgeS001G032082P04LogK : Rat) * L2.lo))) = q11EdgeS001G032082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1105734587108 : Int) * 274877906944 = (276433646777 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G032082P04LogY * q11EdgeS001G032082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P04LogY) * q11EdgeS001G032082P04LogP6) / ((1 : Rat) - (q11EdgeS001G032082P04LogY ^ 2))))) + ((q11EdgeS001G032082P04LogUp - q11EdgeS001G032082P04LogDown) / q11EdgeS001G032082P04LogDown)) + ((q11EdgeS001G032082P04LogK : Rat) * L2.hi))) = q11EdgeS001G032082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G032082P04LogValue : QI := ⟨((276433646357 : Rat) / 274877906944), ((276433646777 : Rat) / 274877906944)⟩
theorem q11EdgeS001G032082P04LogValue_exact : logI q11EdgeS001G032082P04LogArgument = q11EdgeS001G032082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G032082P04LogArgument q11EdgeS001G032082P04LogK q11EdgeS001G032082P04LogPositive q11EdgeS001G032082P04LogValue q11EdgeS001G032082P04LogK_exact q11EdgeS001G032082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P04LogArgument = N3.frac (68766932390110587327385518746070384287272841) (25155165114707730163477834798061346025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25155165114707730163477834798061346025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25155165114707730163477834798061346024999999 rfl
  have hInt7 : (0 : Int) * 25155165114707730163477834798061346025000000 < (68766932390110587327385518746070384287272841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68766932390110587327385518746070384287272840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G032082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082P04LogPositive.lo = N3.frac (276433646357) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G032082P04LogPositive.hi = N3.frac (276433646777) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G032082P04LogValue.lo = N3.frac (276433646357) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G032082P04LogValue.hi = N3.frac (276433646777) (274877906944) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (276433646357 : Int) * 274877906944 = (276433646357 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G032082P04LogPositive.lo = q11EdgeS001G032082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (276433646777 : Int) * 274877906944 = (276433646777 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G032082P04LogPositive.hi = q11EdgeS001G032082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G032082P04AtanMagnitude : Rat := ((8268053642781438227779 : Rat) / 637354964050000000000)
def q11EdgeS001G032082P04AtanReduced : Rat := ((637354964050000000000 : Rat) / 8268053642781438227779)
def q11EdgeS001G032082P04AtanRatio : Rat := ((637354964050000000000 : Rat) / 8268053642781438227779)
def q11EdgeS001G032082P04AtanDown : Rat := ((21189364035 : Rat) / 274877906944)
def q11EdgeS001G032082P04AtanUp : Rat := ((84757456141 : Rat) / 1099511627776)
def q11EdgeS001G032082P04AtanIndex : Nat := 0
theorem q11EdgeS001G032082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G032082P04AtanArgument = q11EdgeS001G032082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G032082P04AtanArgument = N3.frac (8268053642781438227779) (637354964050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt5 : (0 : Int) * 637354964050000000000 ≤ (8268053642781438227779 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8268053642781438227779 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G032082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G032082P04AtanMagnitude = N3.frac (8268053642781438227779) (637354964050000000000) := rfl
  have hInt8 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8268053642781438227779 : Int) * 637354964050000000000 = (8268053642781438227779 : Int) * 637354964050000000000 := rfl
  have hBridge11 : q11EdgeS001G032082P04AtanArgument = q11EdgeS001G032082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G032082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G032082P04AtanMagnitude = q11EdgeS001G032082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G032082P04AtanMagnitude = N3.frac (8268053642781438227779) (637354964050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt5 : (1 : Int) * 637354964050000000000 < (8268053642781438227779 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7630698678731438227778 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G032082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8268053642781438227779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8268053642781438227779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 637354964050000000000 * (8268053642781438227779 : Int) = (637354964050000000000 : Int) * 1 * (8268053642781438227779 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G032082P04AtanMagnitude) = N3.frac (637354964050000000000) (8268053642781438227779) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G032082P04AtanReduced = N3.frac (637354964050000000000) (8268053642781438227779) := rfl
  have hInt14 : (8268053642781438227779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8268053642781438227779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (637354964050000000000 : Int) * 8268053642781438227779 = (637354964050000000000 : Int) * 8268053642781438227779 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G032082P04AtanMagnitude) = q11EdgeS001G032082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G032082P04AtanIndex_exact : atIdx q11EdgeS001G032082P04AtanReduced = q11EdgeS001G032082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G032082P04AtanReduced = N3.frac (637354964050000000000) (8268053642781438227779) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8268053642781438227779 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8268053642781438227778 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (637354964050000000000 : Int) * 8 < (1 : Int) * 8268053642781438227779 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3169213930381438227778 rfl
  have hBridge13 : q11EdgeS001G032082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G032082P04AtanIndex]
theorem q11EdgeS001G032082P04AtanRatio_exact : (q11EdgeS001G032082P04AtanReduced - (q11EdgeS001G032082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G032082P04AtanReduced * ((q11EdgeS001G032082P04AtanIndex : Rat) / 4)) = q11EdgeS001G032082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G032082P04AtanReduced = N3.frac (637354964050000000000) (8268053642781438227779) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G032082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G032082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G032082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G032082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8268053642781438227779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8268053642781438227779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((637354964050000000000 : Int) * 1 - (0 : Int) * 8268053642781438227779) * (8268053642781438227779 : Int) = (637354964050000000000 : Int) * 8268053642781438227779 * 1 := rfl
  have hBridge16 : (q11EdgeS001G032082P04AtanReduced - ((q11EdgeS001G032082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (637354964050000000000) (8268053642781438227779) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8268053642781438227779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (637354964050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8268053642781438227779 * 1 := rfl
  have hBridge22 : (q11EdgeS001G032082P04AtanReduced * ((q11EdgeS001G032082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G032082P04AtanReduced * ((q11EdgeS001G032082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8268053642781438227779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8268053642781438227779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (637354964050000000000 : Int) * 1 * (8268053642781438227779 : Int) = (637354964050000000000 : Int) * 8268053642781438227779 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082P04AtanReduced - ((q11EdgeS001G032082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082P04AtanReduced * ((q11EdgeS001G032082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (637354964050000000000) (8268053642781438227779) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G032082P04AtanRatio = N3.frac (637354964050000000000) (8268053642781438227779) := rfl
  have hInt35 : (8268053642781438227779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8268053642781438227779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (637354964050000000000 : Int) * 8268053642781438227779 = (637354964050000000000 : Int) * 8268053642781438227779 := rfl
  have hBridge38 : ((q11EdgeS001G032082P04AtanReduced - ((q11EdgeS001G032082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082P04AtanReduced * ((q11EdgeS001G032082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G032082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G032082P04AtanDown_exact : rdn q11EdgeS001G032082P04AtanRatio = q11EdgeS001G032082P04AtanDown := by
  have hBridge1 : q11EdgeS001G032082P04AtanRatio = N3.frac (637354964050000000000) (8268053642781438227779) := rfl
  have hInt2 : 0 < (8268053642781438227779 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (84757456140 : Int) * 8268053642781438227779 ≤ (637354964050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2514483255702077886940 rfl
  have hInt4 : (637354964050000000000 : Int) * 1099511627776 < ((84757456140 : Int)+1) * 8268053642781438227779 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5753570387079360340838 rfl
  have hBridge5 : (rdn q11EdgeS001G032082P04AtanRatio) = N3.frac (84757456140) 1099511627776 := root129_rdn_cert (84757456140 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082P04AtanDown = N3.frac (21189364035) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84757456140 : Int) * 274877906944 = (21189364035 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G032082P04AtanRatio) = q11EdgeS001G032082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G032082P04AtanUp_exact : rup q11EdgeS001G032082P04AtanRatio = q11EdgeS001G032082P04AtanUp := by
  have hBridge1 : q11EdgeS001G032082P04AtanRatio = N3.frac (637354964050000000000) (8268053642781438227779) := rfl
  have hInt2 : 0 < (8268053642781438227779 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((84757456141 : Int)-1) * 8268053642781438227779 < (637354964050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2514483255702077886939 rfl
  have hInt4 : (637354964050000000000 : Int) * 1099511627776 ≤ (84757456141 : Int) * 8268053642781438227779 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5753570387079360340839 rfl
  have hBridge5 : (rup q11EdgeS001G032082P04AtanRatio) = N3.frac (84757456141) 1099511627776 := root129_rup_cert (84757456141 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082P04AtanUp = N3.frac (84757456141) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84757456141 : Int) * 1099511627776 = (84757456141 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G032082P04AtanRatio) = q11EdgeS001G032082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G032082P04AtanH0 : Rat := ((27035412813046524588439189647698381185954334726438792727512045313530734356491114121713837683933100460551502932657111 : Rat) / (11 * 2 ^ 380))
def q11EdgeS001G032082P04AtanH1 : Rat := ((357245473669714025453776531456124387072725905852854869819389731808540992244370751819399960291 : Rat) / (33 * 2 ^ 304))
def q11EdgeS001G032082P04AtanH2 : Rat := ((4724903227009851705949109161167880939190037033824574327451936662509891 : Rat) / (55 * 2 ^ 228))
def q11EdgeS001G032082P04AtanH3 : Rat := ((62510065297031852583372137173351634803839071031 : Rat) / (77 * 2 ^ 152))
def q11EdgeS001G032082P04AtanH4 : Rat := ((827095598651187794279471 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G032082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082P04AtanP1 : Rat := ((448989148207751481225 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G032082P04AtanP2 : Rat := ((201591255208322225145062170551181527500625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G032082P04AtanP3 : Rat := ((90512285962116040248881578583780290852565725229612915863265625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G032082P04AtanP4 : Rat := ((40639034176466902666169429518263425009482271769427854971361753970422233159375390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G032082P04AtanP5 : Rat := ((18246485338877575823996737649135746313801801858321516681535916856040380009154548626418486398156728515625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G032082P04AtanP6 : Rat := ((8192473910087868401823755648237553819953687295020752482050851323470042208787367023413943036442708022637348896321289306640625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G032082P04AtanH6_exact : hsum (-q11EdgeS001G032082P04AtanDown ^ 2) 6 0 = q11EdgeS001G032082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G032082P04AtanDown = N3.frac (21189364035) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21189364035 : Int) * (21189364035 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (448989148207751481225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanDown) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P04AtanDown ^ 2) = (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanDown) := pow_two q11EdgeS001G032082P04AtanDown
  have hBridge8 : (q11EdgeS001G032082P04AtanDown ^ 2) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P04AtanDown ^ 2)) = N3.frac (-448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G032082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G032082P04AtanH5_exact : hsum (-q11EdgeS001G032082P04AtanDown ^ 2) 5 1 = q11EdgeS001G032082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G032082P04AtanDown = N3.frac (21189364035) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21189364035 : Int) * (21189364035 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (448989148207751481225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanDown) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P04AtanDown ^ 2) = (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanDown) := pow_two q11EdgeS001G032082P04AtanDown
  have hBridge8 : (q11EdgeS001G032082P04AtanDown ^ 2) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P04AtanDown ^ 2)) = N3.frac (-448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-448989148207751481225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P04AtanDown ^ 2)) * q11EdgeS001G032082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082P04AtanDown ^ 2)) * q11EdgeS001G032082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082P04AtanDown ^ 2)) * q11EdgeS001G032082P04AtanH6)) = q11EdgeS001G032082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P04AtanDown ^ 2) 5 0 q11EdgeS001G032082P04AtanH6 q11EdgeS001G032082P04AtanH5 q11EdgeS001G032082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e004f81e5f9be7bc : q11EdgeS001G032082P04AtanH4 = N3.frac (827095598651187794279471) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G032082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P04AtanH4_exact : hsum (-q11EdgeS001G032082P04AtanDown ^ 2) 4 2 = q11EdgeS001G032082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G032082P04AtanDown = N3.frac (21189364035) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21189364035 : Int) * (21189364035 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (448989148207751481225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanDown) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P04AtanDown ^ 2) = (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanDown) := pow_two q11EdgeS001G032082P04AtanDown
  have hBridge8 : (q11EdgeS001G032082P04AtanDown ^ 2) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P04AtanDown ^ 2)) = N3.frac (-448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P04AtanH4 = N3.frac (827095598651187794279471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e004f81e5f9be7bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-448989148207751481225 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-448989148207751481225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P04AtanDown ^ 2)) * q11EdgeS001G032082P04AtanH5) = N3.frac (-448989148207751481225) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-448989148207751481225 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827095598651187794279471 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082P04AtanDown ^ 2)) * q11EdgeS001G032082P04AtanH5)) = N3.frac (827095598651187794279471) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827095598651187794279471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827095598651187794279471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082P04AtanDown ^ 2)) * q11EdgeS001G032082P04AtanH5)) = q11EdgeS001G032082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P04AtanDown ^ 2) 4 1 q11EdgeS001G032082P04AtanH5 q11EdgeS001G032082P04AtanH4 q11EdgeS001G032082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_132f04b3cda71095 : q11EdgeS001G032082P04AtanH3 = N3.frac (62510065297031852583372137173351634803839071031) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G032082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P04AtanH3_exact : hsum (-q11EdgeS001G032082P04AtanDown ^ 2) 3 3 = q11EdgeS001G032082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G032082P04AtanDown = N3.frac (21189364035) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21189364035 : Int) * (21189364035 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (448989148207751481225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanDown) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P04AtanDown ^ 2) = (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanDown) := pow_two q11EdgeS001G032082P04AtanDown
  have hBridge8 : (q11EdgeS001G032082P04AtanDown ^ 2) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P04AtanDown ^ 2)) = N3.frac (-448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P04AtanH3 = N3.frac (62510065297031852583372137173351634803839071031) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_132f04b3cda71095
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P04AtanH4 = N3.frac (827095598651187794279471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e004f81e5f9be7bc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-448989148207751481225 : Int) * (827095598651187794279471 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-41261883147197454741777926060878742428825775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P04AtanDown ^ 2)) * q11EdgeS001G032082P04AtanH4) = N3.frac (-41261883147197454741777926060878742428825775) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-41261883147197454741777926060878742428825775 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62510065297031852583372137173351634803839071031 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082P04AtanDown ^ 2)) * q11EdgeS001G032082P04AtanH4)) = N3.frac (62510065297031852583372137173351634803839071031) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62510065297031852583372137173351634803839071031 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62510065297031852583372137173351634803839071031 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082P04AtanDown ^ 2)) * q11EdgeS001G032082P04AtanH4)) = q11EdgeS001G032082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P04AtanDown ^ 2) 3 2 q11EdgeS001G032082P04AtanH4 q11EdgeS001G032082P04AtanH3 q11EdgeS001G032082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f8c18a5575e1d9c0 : q11EdgeS001G032082P04AtanH2 = N3.frac (4724903227009851705949109161167880939190037033824574327451936662509891) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G032082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P04AtanH2_exact : hsum (-q11EdgeS001G032082P04AtanDown ^ 2) 2 4 = q11EdgeS001G032082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G032082P04AtanDown = N3.frac (21189364035) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21189364035 : Int) * (21189364035 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (448989148207751481225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanDown) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P04AtanDown ^ 2) = (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanDown) := pow_two q11EdgeS001G032082P04AtanDown
  have hBridge8 : (q11EdgeS001G032082P04AtanDown ^ 2) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P04AtanDown ^ 2)) = N3.frac (-448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P04AtanH2 = N3.frac (4724903227009851705949109161167880939190037033824574327451936662509891) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f8c18a5575e1d9c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P04AtanH3 = N3.frac (62510065297031852583372137173351634803839071031) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_132f04b3cda71095
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-448989148207751481225 : Int) * (62510065297031852583372137173351634803839071031 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-4009477281732179582457098829514811874020076908513285844459748270425 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P04AtanDown ^ 2)) * q11EdgeS001G032082P04AtanH3) = N3.frac (-4009477281732179582457098829514811874020076908513285844459748270425) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-4009477281732179582457098829514811874020076908513285844459748270425 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4724903227009851705949109161167880939190037033824574327451936662509891 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082P04AtanDown ^ 2)) * q11EdgeS001G032082P04AtanH3)) = N3.frac (4724903227009851705949109161167880939190037033824574327451936662509891) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4724903227009851705949109161167880939190037033824574327451936662509891 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4724903227009851705949109161167880939190037033824574327451936662509891 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082P04AtanDown ^ 2)) * q11EdgeS001G032082P04AtanH3)) = q11EdgeS001G032082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P04AtanDown ^ 2) 2 3 q11EdgeS001G032082P04AtanH3 q11EdgeS001G032082P04AtanH2 q11EdgeS001G032082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_eac0b0eb0629f2bd : q11EdgeS001G032082P04AtanH1 = N3.frac (357245473669714025453776531456124387072725905852854869819389731808540992244370751819399960291) (((33 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G032082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P04AtanH1_exact : hsum (-q11EdgeS001G032082P04AtanDown ^ 2) 1 5 = q11EdgeS001G032082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G032082P04AtanDown = N3.frac (21189364035) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21189364035 : Int) * (21189364035 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (448989148207751481225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanDown) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P04AtanDown ^ 2) = (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanDown) := pow_two q11EdgeS001G032082P04AtanDown
  have hBridge8 : (q11EdgeS001G032082P04AtanDown ^ 2) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P04AtanDown ^ 2)) = N3.frac (-448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P04AtanH1 = N3.frac (357245473669714025453776531456124387072725905852854869819389731808540992244370751819399960291) (((33 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_eac0b0eb0629f2bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P04AtanH2 = N3.frac (4724903227009851705949109161167880939190037033824574327451936662509891) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f8c18a5575e1d9c0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-448989148207751481225 : Int) * (4724903227009851705949109161167880939190037033824574327451936662509891 : Int) * (((11 * 2 ^ 304 : Nat) : Int) : Int) = (-424286055051841909823303234642056424110843810783303430856995759276705504658836156292659295 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P04AtanDown ^ 2)) * q11EdgeS001G032082P04AtanH2) = N3.frac (-424286055051841909823303234642056424110843810783303430856995759276705504658836156292659295) (((11 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 304 : Nat) : Int) + (-424286055051841909823303234642056424110843810783303430856995759276705504658836156292659295 : Int) * 3) * (((33 * 2 ^ 304 : Nat) : Int) : Int) = (357245473669714025453776531456124387072725905852854869819389731808540992244370751819399960291 : Int) * 3 * ((11 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082P04AtanDown ^ 2)) * q11EdgeS001G032082P04AtanH2)) = N3.frac (357245473669714025453776531456124387072725905852854869819389731808540992244370751819399960291) (((33 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (357245473669714025453776531456124387072725905852854869819389731808540992244370751819399960291 : Int) * ((33 * 2 ^ 304 : Nat) : Int) = (357245473669714025453776531456124387072725905852854869819389731808540992244370751819399960291 : Int) * ((33 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082P04AtanDown ^ 2)) * q11EdgeS001G032082P04AtanH2)) = q11EdgeS001G032082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P04AtanDown ^ 2) 1 4 q11EdgeS001G032082P04AtanH2 q11EdgeS001G032082P04AtanH1 q11EdgeS001G032082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3ddd51c3ca159302 : q11EdgeS001G032082P04AtanH0 = N3.frac (27035412813046524588439189647698381185954334726438792727512045313530734356491114121713837683933100460551502932657111) (((11 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G032082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P04AtanH0_exact : hsum (-q11EdgeS001G032082P04AtanDown ^ 2) 0 6 = q11EdgeS001G032082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G032082P04AtanDown = N3.frac (21189364035) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21189364035 : Int) * (21189364035 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (448989148207751481225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanDown) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P04AtanDown ^ 2) = (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanDown) := pow_two q11EdgeS001G032082P04AtanDown
  have hBridge8 : (q11EdgeS001G032082P04AtanDown ^ 2) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P04AtanDown ^ 2)) = N3.frac (-448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P04AtanH0 = N3.frac (27035412813046524588439189647698381185954334726438792727512045313530734356491114121713837683933100460551502932657111) (((11 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3ddd51c3ca159302
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P04AtanH1 = N3.frac (357245473669714025453776531456124387072725905852854869819389731808540992244370751819399960291) (((33 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_eac0b0eb0629f2bd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-448989148207751481225 : Int) * (357245473669714025453776531456124387072725905852854869819389731808540992244370751819399960291 : Int) * (((11 * 2 ^ 380 : Nat) : Int) : Int) = (-53466446974679870002650421150353305037986022006201856702406401888199361413218173633470366300279042503053810678825 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((33 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P04AtanDown ^ 2)) * q11EdgeS001G032082P04AtanH1) = N3.frac (-53466446974679870002650421150353305037986022006201856702406401888199361413218173633470366300279042503053810678825) (((11 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 380 : Nat) : Int) + (-53466446974679870002650421150353305037986022006201856702406401888199361413218173633470366300279042503053810678825 : Int) * 1) * (((11 * 2 ^ 380 : Nat) : Int) : Int) = (27035412813046524588439189647698381185954334726438792727512045313530734356491114121713837683933100460551502932657111 : Int) * 1 * ((11 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082P04AtanDown ^ 2)) * q11EdgeS001G032082P04AtanH1)) = N3.frac (27035412813046524588439189647698381185954334726438792727512045313530734356491114121713837683933100460551502932657111) (((11 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (27035412813046524588439189647698381185954334726438792727512045313530734356491114121713837683933100460551502932657111 : Int) * ((11 * 2 ^ 380 : Nat) : Int) = (27035412813046524588439189647698381185954334726438792727512045313530734356491114121713837683933100460551502932657111 : Int) * ((11 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082P04AtanDown ^ 2)) * q11EdgeS001G032082P04AtanH1)) = q11EdgeS001G032082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P04AtanDown ^ 2) 0 5 q11EdgeS001G032082P04AtanH1 q11EdgeS001G032082P04AtanH0 q11EdgeS001G032082P04AtanH1_exact hBridge33
theorem q11EdgeS001G032082P04AtanP0_exact : (q11EdgeS001G032082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G032082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G032082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4ca180eb27ec1542 : q11EdgeS001G032082P04AtanP1 = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G032082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P04AtanP1_exact : (q11EdgeS001G032082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G032082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G032082P04AtanP1 = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4ca180eb27ec1542
  have hBridge2 : q11EdgeS001G032082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082P04AtanDown = N3.frac (21189364035) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21189364035 : Int) * (21189364035 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (448989148207751481225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanDown) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P04AtanDown ^ 2) = (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanDown) := pow_two q11EdgeS001G032082P04AtanDown
  have hBridge10 : (q11EdgeS001G032082P04AtanDown ^ 2) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (448989148207751481225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (448989148207751481225 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P04AtanP0 * (q11EdgeS001G032082P04AtanDown ^ 2)) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (448989148207751481225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (448989148207751481225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P04AtanP0 * (q11EdgeS001G032082P04AtanDown ^ 2)) = q11EdgeS001G032082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P04AtanDown ^ 2) 0 q11EdgeS001G032082P04AtanP0 q11EdgeS001G032082P04AtanP1 q11EdgeS001G032082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6d45e1ddeefb53bf : q11EdgeS001G032082P04AtanP2 = N3.frac (201591255208322225145062170551181527500625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G032082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P04AtanP2_exact : (q11EdgeS001G032082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G032082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G032082P04AtanP2 = N3.frac (201591255208322225145062170551181527500625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6d45e1ddeefb53bf
  have hBridge2 : q11EdgeS001G032082P04AtanP1 = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4ca180eb27ec1542
  have hBridge3 : q11EdgeS001G032082P04AtanDown = N3.frac (21189364035) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21189364035 : Int) * (21189364035 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (448989148207751481225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanDown) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P04AtanDown ^ 2) = (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanDown) := pow_two q11EdgeS001G032082P04AtanDown
  have hBridge10 : (q11EdgeS001G032082P04AtanDown ^ 2) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (448989148207751481225 : Int) * (448989148207751481225 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (201591255208322225145062170551181527500625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P04AtanP1 * (q11EdgeS001G032082P04AtanDown ^ 2)) = N3.frac (201591255208322225145062170551181527500625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (201591255208322225145062170551181527500625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (201591255208322225145062170551181527500625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P04AtanP1 * (q11EdgeS001G032082P04AtanDown ^ 2)) = q11EdgeS001G032082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P04AtanDown ^ 2) 1 q11EdgeS001G032082P04AtanP1 q11EdgeS001G032082P04AtanP2 q11EdgeS001G032082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5e9a91408df9cd6b : q11EdgeS001G032082P04AtanP3 = N3.frac (90512285962116040248881578583780290852565725229612915863265625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G032082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P04AtanP3_exact : (q11EdgeS001G032082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G032082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G032082P04AtanP3 = N3.frac (90512285962116040248881578583780290852565725229612915863265625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5e9a91408df9cd6b
  have hBridge2 : q11EdgeS001G032082P04AtanP2 = N3.frac (201591255208322225145062170551181527500625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6d45e1ddeefb53bf
  have hBridge3 : q11EdgeS001G032082P04AtanDown = N3.frac (21189364035) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21189364035 : Int) * (21189364035 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (448989148207751481225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanDown) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P04AtanDown ^ 2) = (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanDown) := pow_two q11EdgeS001G032082P04AtanDown
  have hBridge10 : (q11EdgeS001G032082P04AtanDown ^ 2) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (201591255208322225145062170551181527500625 : Int) * (448989148207751481225 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (90512285962116040248881578583780290852565725229612915863265625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P04AtanP2 * (q11EdgeS001G032082P04AtanDown ^ 2)) = N3.frac (90512285962116040248881578583780290852565725229612915863265625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90512285962116040248881578583780290852565725229612915863265625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (90512285962116040248881578583780290852565725229612915863265625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P04AtanP2 * (q11EdgeS001G032082P04AtanDown ^ 2)) = q11EdgeS001G032082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P04AtanDown ^ 2) 2 q11EdgeS001G032082P04AtanP2 q11EdgeS001G032082P04AtanP3 q11EdgeS001G032082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ade491bc02e8cee6 : q11EdgeS001G032082P04AtanP4 = N3.frac (40639034176466902666169429518263425009482271769427854971361753970422233159375390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G032082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P04AtanP4_exact : (q11EdgeS001G032082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G032082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G032082P04AtanP4 = N3.frac (40639034176466902666169429518263425009482271769427854971361753970422233159375390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ade491bc02e8cee6
  have hBridge2 : q11EdgeS001G032082P04AtanP3 = N3.frac (90512285962116040248881578583780290852565725229612915863265625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5e9a91408df9cd6b
  have hBridge3 : q11EdgeS001G032082P04AtanDown = N3.frac (21189364035) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21189364035 : Int) * (21189364035 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (448989148207751481225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanDown) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P04AtanDown ^ 2) = (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanDown) := pow_two q11EdgeS001G032082P04AtanDown
  have hBridge10 : (q11EdgeS001G032082P04AtanDown ^ 2) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90512285962116040248881578583780290852565725229612915863265625 : Int) * (448989148207751481225 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (40639034176466902666169429518263425009482271769427854971361753970422233159375390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P04AtanP3 * (q11EdgeS001G032082P04AtanDown ^ 2)) = N3.frac (40639034176466902666169429518263425009482271769427854971361753970422233159375390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40639034176466902666169429518263425009482271769427854971361753970422233159375390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (40639034176466902666169429518263425009482271769427854971361753970422233159375390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P04AtanP3 * (q11EdgeS001G032082P04AtanDown ^ 2)) = q11EdgeS001G032082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P04AtanDown ^ 2) 3 q11EdgeS001G032082P04AtanP3 q11EdgeS001G032082P04AtanP4 q11EdgeS001G032082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3ce5bdf16043a3d3 : q11EdgeS001G032082P04AtanP5 = N3.frac (18246485338877575823996737649135746313801801858321516681535916856040380009154548626418486398156728515625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G032082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P04AtanP5_exact : (q11EdgeS001G032082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G032082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G032082P04AtanP5 = N3.frac (18246485338877575823996737649135746313801801858321516681535916856040380009154548626418486398156728515625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3ce5bdf16043a3d3
  have hBridge2 : q11EdgeS001G032082P04AtanP4 = N3.frac (40639034176466902666169429518263425009482271769427854971361753970422233159375390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ade491bc02e8cee6
  have hBridge3 : q11EdgeS001G032082P04AtanDown = N3.frac (21189364035) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21189364035 : Int) * (21189364035 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (448989148207751481225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanDown) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P04AtanDown ^ 2) = (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanDown) := pow_two q11EdgeS001G032082P04AtanDown
  have hBridge10 : (q11EdgeS001G032082P04AtanDown ^ 2) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40639034176466902666169429518263425009482271769427854971361753970422233159375390625 : Int) * (448989148207751481225 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (18246485338877575823996737649135746313801801858321516681535916856040380009154548626418486398156728515625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P04AtanP4 * (q11EdgeS001G032082P04AtanDown ^ 2)) = N3.frac (18246485338877575823996737649135746313801801858321516681535916856040380009154548626418486398156728515625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18246485338877575823996737649135746313801801858321516681535916856040380009154548626418486398156728515625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (18246485338877575823996737649135746313801801858321516681535916856040380009154548626418486398156728515625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P04AtanP4 * (q11EdgeS001G032082P04AtanDown ^ 2)) = q11EdgeS001G032082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P04AtanDown ^ 2) 4 q11EdgeS001G032082P04AtanP4 q11EdgeS001G032082P04AtanP5 q11EdgeS001G032082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_919788a279d7fc96 : q11EdgeS001G032082P04AtanP6 = N3.frac (8192473910087868401823755648237553819953687295020752482050851323470042208787367023413943036442708022637348896321289306640625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G032082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P04AtanP6_exact : (q11EdgeS001G032082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G032082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G032082P04AtanP6 = N3.frac (8192473910087868401823755648237553819953687295020752482050851323470042208787367023413943036442708022637348896321289306640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_919788a279d7fc96
  have hBridge2 : q11EdgeS001G032082P04AtanP5 = N3.frac (18246485338877575823996737649135746313801801858321516681535916856040380009154548626418486398156728515625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3ce5bdf16043a3d3
  have hBridge3 : q11EdgeS001G032082P04AtanDown = N3.frac (21189364035) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21189364035 : Int) * (21189364035 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (448989148207751481225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanDown) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P04AtanDown ^ 2) = (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanDown) := pow_two q11EdgeS001G032082P04AtanDown
  have hBridge10 : (q11EdgeS001G032082P04AtanDown ^ 2) = N3.frac (448989148207751481225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18246485338877575823996737649135746313801801858321516681535916856040380009154548626418486398156728515625 : Int) * (448989148207751481225 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (8192473910087868401823755648237553819953687295020752482050851323470042208787367023413943036442708022637348896321289306640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P04AtanP5 * (q11EdgeS001G032082P04AtanDown ^ 2)) = N3.frac (8192473910087868401823755648237553819953687295020752482050851323470042208787367023413943036442708022637348896321289306640625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8192473910087868401823755648237553819953687295020752482050851323470042208787367023413943036442708022637348896321289306640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (8192473910087868401823755648237553819953687295020752482050851323470042208787367023413943036442708022637348896321289306640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P04AtanP5 * (q11EdgeS001G032082P04AtanDown ^ 2)) = q11EdgeS001G032082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P04AtanDown ^ 2) 5 q11EdgeS001G032082P04AtanP5 q11EdgeS001G032082P04AtanP6 q11EdgeS001G032082P04AtanP5_exact hBridge19
def q11EdgeS001G032082P04AtanSeries : QI := ⟨((562696158651843093853204807808811657270626300871495977783556884463197870630168640429978559842498161635054486596028956231221249003449838163126927755055 : Rat) / (143 * 2 ^ 494)), ((562696158658498940910822820088571943939176829014449579394159783832572948649495493896595511478686364124151717379898738140705929123869203978044997368017 : Rat) / (143 * 2 ^ 494))⟩
def q11EdgeS001G032082P04AtanShifted : QI := ⟨((562696158651843093853204807808811657270626300871495977783556884463197870630168640429978559842498161635054486596028956231221249003449838163126927755055 : Rat) / (143 * 2 ^ 494)), ((562696158658498940910822820088571943939176829014449579394159783832572948649495493896595511478686364124151717379898738140705929123869203978044997368017 : Rat) / (143 * 2 ^ 494))⟩
def q11EdgeS001G032082P04AtanPositive : QI := ⟨((1041992198976494162096709950697177810231279396189526726604887237741178467619386870563648494300334020333270561305302345483954277414462480288997768281220097018777610751 : Rat) / (13637542724609375 * 2 ^ 494)), ((1041992198977128913139475369987467688754400670354413147416471061634488293751621014700035932730442727382824791408468281230638804076779465513075390566198540486444013057 : Rat) / (13637542724609375 * 2 ^ 494))⟩
def q11EdgeS001G032082P04AtanValue : QI := ⟨((205314832419 : Rat) / 137438953472), ((821259329677 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0456acacc3d57756 : q11EdgeS001G032082P04AtanSeries.lo = N3.frac (562696158651843093853204807808811657270626300871495977783556884463197870630168640429978559842498161635054486596028956231221249003449838163126927755055) (((143 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G032082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a78eea5ecced244 : q11EdgeS001G032082P04AtanSeries.hi = N3.frac (562696158658498940910822820088571943939176829014449579394159783832572948649495493896595511478686364124151717379898738140705929123869203978044997368017) (((143 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G032082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P04AtanSeries_exact : atser q11EdgeS001G032082P04AtanRatio = q11EdgeS001G032082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G032082P04AtanRatio q11EdgeS001G032082P04AtanDown q11EdgeS001G032082P04AtanUp q11EdgeS001G032082P04AtanH0 q11EdgeS001G032082P04AtanP6 q11EdgeS001G032082P04AtanSeries
    q11EdgeS001G032082P04AtanDown_exact q11EdgeS001G032082P04AtanUp_exact q11EdgeS001G032082P04AtanH0_exact q11EdgeS001G032082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P04AtanDown = N3.frac (21189364035) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G032082P04AtanUp = N3.frac (84757456141) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G032082P04AtanH0 = N3.frac (27035412813046524588439189647698381185954334726438792727512045313530734356491114121713837683933100460551502932657111) (((11 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3ddd51c3ca159302
  have hBridge7 : q11EdgeS001G032082P04AtanP6 = N3.frac (8192473910087868401823755648237553819953687295020752482050851323470042208787367023413943036442708022637348896321289306640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_919788a279d7fc96
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (21189364035 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21189364035 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G032082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (21189364035 : Int) * (27035412813046524588439189647698381185954334726438792727512045313530734356491114121713837683933100460551502932657111 : Int) * (((11 * 2 ^ 418 : Nat) : Int) : Int) = (572863203932146206896016541905484398829381427404753718249163287995818441440571682367723804781759736244851952506441614810402885 : Int) * 274877906944 * ((11 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanH0) = N3.frac (572863203932146206896016541905484398829381427404753718249163287995818441440571682367723804781759736244851952506441614810402885) (((11 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21189364035 : Int) * (8192473910087868401823755648237553819953687295020752482050851323470042208787367023413943036442708022637348896321289306640625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (173593312028091702403417216341392934048903526934749167221805292074668263778810995768272407493937811712877806551457271438960946044921875 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanP6) = N3.frac (173593312028091702403417216341392934048903526934749167221805292074668263778810995768272407493937811712877806551457271438960946044921875) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (173593312028091702403417216341392934048903526934749167221805292074668263778810995768272407493937811712877806551457271438960946044921875 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (173593312028091702403417216341392934048903526934749167221805292074668263778810995768272407493937811712877806551457271438960946044921875 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanP6) / (13 : Rat)) = N3.frac (173593312028091702403417216341392934048903526934749167221805292074668263778810995768272407493937811712877806551457271438960946044921875) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((11 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : ((572863203932146206896016541905484398829381427404753718249163287995818441440571682367723804781759736244851952506441614810402885 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (173593312028091702403417216341392934048903526934749167221805292074668263778810995768272407493937811712877806551457271438960946044921875 : Int) * ((11 * 2 ^ 418 : Nat) : Int)) * (((143 * 2 ^ 494 : Nat) : Int) : Int) = (562696158651843093853204807808811657270626300871495977783556884463197870630168640429978559842498161635054486596028956231221249003449838163126927755055 : Int) * ((11 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanH0) - ((q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanP6) / (13 : Rat))) = N3.frac (562696158651843093853204807808811657270626300871495977783556884463197870630168640429978559842498161635054486596028956231221249003449838163126927755055) (((143 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((11 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt37 : ((572863203932146206896016541905484398829381427404753718249163287995818441440571682367723804781759736244851952506441614810402885 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (173593312028091702403417216341392934048903526934749167221805292074668263778810995768272407493937811712877806551457271438960946044921875 : Int) * ((11 * 2 ^ 418 : Nat) : Int)) * (((143 * 2 ^ 494 : Nat) : Int) : Int) = (562696158651846912906069425826264532449385811516045053661149448944876750346594283131781693684405063628019353227886639542965381063421495303939916036305 : Int) * ((11 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanH0) + ((q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanP6) / (13 : Rat))) = N3.frac (562696158651846912906069425826264532449385811516045053661149448944876750346594283131781693684405063628019353227886639542965381063421495303939916036305) (((143 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((84757456141 : Int) * 274877906944 - (21189364035 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G032082P04AtanUp - q11EdgeS001G032082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt47 : ((562696158651846912906069425826264532449385811516045053661149448944876750346594283131781693684405063628019353227886639542965381063421495303939916036305 : Int) * 1099511627776 + (1 : Int) * ((143 * 2 ^ 494 : Nat) : Int)) * (((143 * 2 ^ 494 : Nat) : Int) : Int) = (562696158658498940910822820088571943939176829014449579394159783832572948649495493896595511478686364124151717379898738140705929123869203978044997368017 : Int) * ((143 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanH0) + ((q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G032082P04AtanUp - q11EdgeS001G032082P04AtanDown)) = N3.frac (562696158658498940910822820088571943939176829014449579394159783832572948649495493896595511478686364124151717379898738140705929123869203978044997368017) (((143 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G032082P04AtanSeries.lo = N3.frac (562696158651843093853204807808811657270626300871495977783556884463197870630168640429978559842498161635054486596028956231221249003449838163126927755055) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0456acacc3d57756
  have hBridge52 : q11EdgeS001G032082P04AtanSeries.hi = N3.frac (562696158658498940910822820088571943939176829014449579394159783832572948649495493896595511478686364124151717379898738140705929123869203978044997368017) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1a78eea5ecced244
  have hInt53 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt54 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt55 : (562696158651843093853204807808811657270626300871495977783556884463197870630168640429978559842498161635054486596028956231221249003449838163126927755055 : Int) * ((143 * 2 ^ 494 : Nat) : Int) = (562696158651843093853204807808811657270626300871495977783556884463197870630168640429978559842498161635054486596028956231221249003449838163126927755055 : Int) * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanH0) - ((q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanP6) / (13 : Rat))) = q11EdgeS001G032082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt58 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt59 : (562696158658498940910822820088571943939176829014449579394159783832572948649495493896595511478686364124151717379898738140705929123869203978044997368017 : Int) * ((143 * 2 ^ 494 : Nat) : Int) = (562696158658498940910822820088571943939176829014449579394159783832572948649495493896595511478686364124151717379898738140705929123869203978044997368017 : Int) * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanH0) + ((q11EdgeS001G032082P04AtanDown * q11EdgeS001G032082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G032082P04AtanUp - q11EdgeS001G032082P04AtanDown)) = q11EdgeS001G032082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b0ae0e63b2bcd4ef : q11EdgeS001G032082P04AtanShifted.lo = N3.frac (562696158651843093853204807808811657270626300871495977783556884463197870630168640429978559842498161635054486596028956231221249003449838163126927755055) (((143 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G032082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0aa805a751a49cec : q11EdgeS001G032082P04AtanShifted.hi = N3.frac (562696158658498940910822820088571943939176829014449579394159783832572948649495493896595511478686364124151717379898738140705929123869203978044997368017) (((143 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G032082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P04AtanShifted_exact : atanS q11EdgeS001G032082P04AtanReduced = q11EdgeS001G032082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G032082P04AtanReduced q11EdgeS001G032082P04AtanRatio q11EdgeS001G032082P04AtanIndex q11EdgeS001G032082P04AtanSeries q11EdgeS001G032082P04AtanShifted
    q11EdgeS001G032082P04AtanIndex_exact q11EdgeS001G032082P04AtanRatio_exact q11EdgeS001G032082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P04AtanSeries.lo = N3.frac (562696158651843093853204807808811657270626300871495977783556884463197870630168640429978559842498161635054486596028956231221249003449838163126927755055) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0456acacc3d57756
  have hBridge5 : q11EdgeS001G032082P04AtanSeries.hi = N3.frac (562696158658498940910822820088571943939176829014449579394159783832572948649495493896595511478686364124151717379898738140705929123869203978044997368017) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1a78eea5ecced244
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt8 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt9 : ((0 : Int) * ((143 * 2 ^ 494 : Nat) : Int) + (562696158651843093853204807808811657270626300871495977783556884463197870630168640429978559842498161635054486596028956231221249003449838163126927755055 : Int) * 1) * (((143 * 2 ^ 494 : Nat) : Int) : Int) = (562696158651843093853204807808811657270626300871495977783556884463197870630168640429978559842498161635054486596028956231221249003449838163126927755055 : Int) * 1 * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G032082P04AtanSeries.lo) = N3.frac (562696158651843093853204807808811657270626300871495977783556884463197870630168640429978559842498161635054486596028956231221249003449838163126927755055) (((143 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt13 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt14 : ((0 : Int) * ((143 * 2 ^ 494 : Nat) : Int) + (562696158658498940910822820088571943939176829014449579394159783832572948649495493896595511478686364124151717379898738140705929123869203978044997368017 : Int) * 1) * (((143 * 2 ^ 494 : Nat) : Int) : Int) = (562696158658498940910822820088571943939176829014449579394159783832572948649495493896595511478686364124151717379898738140705929123869203978044997368017 : Int) * 1 * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G032082P04AtanSeries.hi) = N3.frac (562696158658498940910822820088571943939176829014449579394159783832572948649495493896595511478686364124151717379898738140705929123869203978044997368017) (((143 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G032082P04AtanShifted.lo = N3.frac (562696158651843093853204807808811657270626300871495977783556884463197870630168640429978559842498161635054486596028956231221249003449838163126927755055) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b0ae0e63b2bcd4ef
  have hBridge17 : q11EdgeS001G032082P04AtanShifted.hi = N3.frac (562696158658498940910822820088571943939176829014449579394159783832572948649495493896595511478686364124151717379898738140705929123869203978044997368017) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0aa805a751a49cec
  have hInt18 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt19 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt20 : (562696158651843093853204807808811657270626300871495977783556884463197870630168640429978559842498161635054486596028956231221249003449838163126927755055 : Int) * ((143 * 2 ^ 494 : Nat) : Int) = (562696158651843093853204807808811657270626300871495977783556884463197870630168640429978559842498161635054486596028956231221249003449838163126927755055 : Int) * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G032082P04AtanSeries.lo) = q11EdgeS001G032082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt23 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt24 : (562696158658498940910822820088571943939176829014449579394159783832572948649495493896595511478686364124151717379898738140705929123869203978044997368017 : Int) * ((143 * 2 ^ 494 : Nat) : Int) = (562696158658498940910822820088571943939176829014449579394159783832572948649495493896595511478686364124151717379898738140705929123869203978044997368017 : Int) * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G032082P04AtanSeries.hi) = q11EdgeS001G032082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G032082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bc28016438acc1bd : q11EdgeS001G032082P04AtanPositive.lo = N3.frac (1041992198976494162096709950697177810231279396189526726604887237741178467619386870563648494300334020333270561305302345483954277414462480288997768281220097018777610751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G032082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b292696a84f222cd : q11EdgeS001G032082P04AtanPositive.hi = N3.frac (1041992198977128913139475369987467688754400670354413147416471061634488293751621014700035932730442727382824791408468281230638804076779465513075390566198540486444013057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G032082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P04AtanPositive_exact : atanP q11EdgeS001G032082P04AtanMagnitude = q11EdgeS001G032082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G032082P04AtanMagnitude q11EdgeS001G032082P04AtanReduced q11EdgeS001G032082P04AtanShifted q11EdgeS001G032082P04AtanPositive
    q11EdgeS001G032082P04AtanReduced_exact q11EdgeS001G032082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P04AtanMagnitude = N3.frac (8268053642781438227779) (637354964050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt7 : (1 : Int) * 637354964050000000000 < (8268053642781438227779 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7630698678731438227778 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G032082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G032082P04AtanShifted.lo = N3.frac (562696158651843093853204807808811657270626300871495977783556884463197870630168640429978559842498161635054486596028956231221249003449838163126927755055) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b0ae0e63b2bcd4ef
  have hBridge24 : q11EdgeS001G032082P04AtanShifted.hi = N3.frac (562696158658498940910822820088571943939176829014449579394159783832572948649495493896595511478686364124151717379898738140705929123869203978044997368017) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0aa805a751a49cec
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((143 * 2 ^ 494 : Nat) : Int) - (562696158658498940910822820088571943939176829014449579394159783832572948649495493896595511478686364124151717379898738140705929123869203978044997368017 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1041992198976494162096709950697177810231279396189526726604887237741178467619386870563648494300334020333270561305302345483954277414462480288997768281220097018777610751 : Int) * 100000000000000000000 * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082P04AtanShifted.hi) = N3.frac (1041992198976494162096709950697177810231279396189526726604887237741178467619386870563648494300334020333270561305302345483954277414462480288997768281220097018777610751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt42 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((143 * 2 ^ 494 : Nat) : Int) - (562696158651843093853204807808811657270626300871495977783556884463197870630168640429978559842498161635054486596028956231221249003449838163126927755055 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1041992198977128913139475369987467688754400670354413147416471061634488293751621014700035932730442727382824791408468281230638804076779465513075390566198540486444013057 : Int) * 200000000000000000000 * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082P04AtanShifted.lo) = N3.frac (1041992198977128913139475369987467688754400670354413147416471061634488293751621014700035932730442727382824791408468281230638804076779465513075390566198540486444013057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G032082P04AtanPositive.lo = N3.frac (1041992198976494162096709950697177810231279396189526726604887237741178467619386870563648494300334020333270561305302345483954277414462480288997768281220097018777610751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bc28016438acc1bd
  have hBridge46 : q11EdgeS001G032082P04AtanPositive.hi = N3.frac (1041992198977128913139475369987467688754400670354413147416471061634488293751621014700035932730442727382824791408468281230638804076779465513075390566198540486444013057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b292696a84f222cd
  have hInt47 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (1041992198976494162096709950697177810231279396189526726604887237741178467619386870563648494300334020333270561305302345483954277414462480288997768281220097018777610751 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1041992198976494162096709950697177810231279396189526726604887237741178467619386870563648494300334020333270561305302345483954277414462480288997768281220097018777610751 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082P04AtanShifted.hi) = q11EdgeS001G032082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (1041992198977128913139475369987467688754400670354413147416471061634488293751621014700035932730442727382824791408468281230638804076779465513075390566198540486444013057 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1041992198977128913139475369987467688754400670354413147416471061634488293751621014700035932730442727382824791408468281230638804076779465513075390566198540486444013057 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082P04AtanShifted.lo) = q11EdgeS001G032082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G032082P04AtanValue_exact : atanI q11EdgeS001G032082P04AtanArgument = q11EdgeS001G032082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G032082P04AtanArgument q11EdgeS001G032082P04AtanMagnitude q11EdgeS001G032082P04AtanPositive q11EdgeS001G032082P04AtanValue
    q11EdgeS001G032082P04AtanMagnitude_exact q11EdgeS001G032082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P04AtanArgument = N3.frac (8268053642781438227779) (637354964050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt7 : (0 : Int) * 637354964050000000000 ≤ (8268053642781438227779 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8268053642781438227779 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G032082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082P04AtanPositive.lo = N3.frac (1041992198976494162096709950697177810231279396189526726604887237741178467619386870563648494300334020333270561305302345483954277414462480288997768281220097018777610751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bc28016438acc1bd
  have hBridge10 : q11EdgeS001G032082P04AtanPositive.hi = N3.frac (1041992198977128913139475369987467688754400670354413147416471061634488293751621014700035932730442727382824791408468281230638804076779465513075390566198540486444013057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b292696a84f222cd
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1642518659352 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) ≤ (1041992198976494162096709950697177810231279396189526726604887237741178467619386870563648494300334020333270561305302345483954277414462480288997768281220097018777610751 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27136942464175840165478979796031025685087425936677736913852023971983606023130953735180538202669592644732647430851988043536005138396821519067462040815634576127819776 rfl
  have hInt13 : (1041992198976494162096709950697177810231279396189526726604887237741178467619386870563648494300334020333270561305302345483954277414462480288997768281220097018777610751 : Int) * 1099511627776 < ((1642518659352 : Int)+1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 670378749247053674033846651235879570755614971565026754606240859194310391869410427010450356700579394661291182491587304259665651927444154729056749159184365423872180223 rfl
  have hBridge14 : (rdn q11EdgeS001G032082P04AtanPositive.lo) = N3.frac (1642518659352) 1099511627776 := root129_rdn_cert (1642518659352 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1642518659354 : Int)-1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) < (1041992198977128913139475369987467688754400670354413147416471061634488293751621014700035932730442727382824791408468281230638804076779465513075390566198540486444013057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27537403016465878355928354618495438533828597138026450997367827753995651096147753477352139985518441257147241379742601376555051491082432003284181045495658191867871231 rfl
  have hInt17 : (1041992198977128913139475369987467688754400670354413147416471061634488293751621014700035932730442727382824791408468281230638804076779465513075390566198540486444013057 : Int) * 1099511627776 ≤ (1642518659354 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 669978288694763635843397276413415157906873800363678040522725055412298346796393627268278754917730546048876588542696690926646605574758544244840030154504341808132128768 rfl
  have hBridge18 : (rup q11EdgeS001G032082P04AtanPositive.hi) = N3.frac (1642518659354) 1099511627776 := root129_rup_cert (1642518659354 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G032082P04AtanValue.lo = N3.frac (205314832419) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G032082P04AtanValue.hi = N3.frac (821259329677) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1642518659352 : Int) * 137438953472 = (205314832419 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G032082P04AtanPositive.lo) = q11EdgeS001G032082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1642518659354 : Int) * 549755813888 = (821259329677 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G032082P04AtanPositive.hi) = q11EdgeS001G032082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G032082P04 : EV := ⟨⟨((-346208997225 : Rat) / 549755813888), ((-86552249133 : Rat) / 137438953472)⟩, ⟨((276433646357 : Rat) / 549755813888), ((276433646777 : Rat) / 549755813888)⟩, ⟨((205314832419 : Rat) / 137438953472), ((821259329677 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G032082P04AtU_exact : edge q11EdgeS001G032082P04U q11EdgeS001G032082Y = q11EdgeS001G032082P04 := by
  refine q11Edge082_exact q11EdgeS001G032082P04U q11EdgeS001G032082Y q11EdgeS001G032082P04LogArgument q11EdgeS001G032082P04AtanArgument q11EdgeS001G032082P04LogValue q11EdgeS001G032082P04AtanValue q11EdgeS001G032082P04
    q11EdgeS001G032082P04LogArgument_exact q11EdgeS001G032082P04AtanArgument_exact q11EdgeS001G032082P04LogValue_exact q11EdgeS001G032082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P04U = N3.frac (8268053642781438227779) (5015492509685138605000) := rfl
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
  have hInt18 : (0 : Int) * 5015492509685138605000 ≤ (8268053642781438227779 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8268053642781438227779 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G032082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003098501937027721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003098501937027720 rfl
  have hInt22 : (0 : Int) * 1003098501937027721 ≤ (127470992810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127470992810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G032082P04LogValue.lo = N3.frac (276433646357) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G032082P04LogValue.hi = N3.frac (276433646777) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (276433646357 : Int) * (549755813888 : Int) = (276433646357 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P04LogValue.lo) = N3.frac (276433646357) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (276433646777 : Int) * (549755813888 : Int) = (276433646777 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P04LogValue.hi) = N3.frac (276433646777) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G032082P04AtanValue.lo = N3.frac (205314832419) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G032082P04AtanValue.hi = N3.frac (821259329677) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((276433646357 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-273322167531 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P04LogValue.lo) - (1 : Rat)) = N3.frac (-273322167531) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8268053642781438227779 : Int) * (-273322167531 : Int) * (2757296166711121096409863946240000 : Int) = (-2259842342907603088110139576043649 : Int) * 5015492509685138605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2259842342907603088110139576043649) (2757296166711121096409863946240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077068815121531678285103104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (127470992810000000 : Int) * (205314832419 : Int) * (1077068815121531678285103104 : Int) = (204466293180224249276484375 : Int) * 1003098501937027721 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G032082Y * q11EdgeS001G032082P04AtanValue.lo) = N3.frac (204466293180224249276484375) (1077068815121531678285103104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077068815121531678285103104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2259842342907603088110139576043649 : Int) * 1077068815121531678285103104 + (204466293180224249276484375 : Int) * 2757296166711121096409863946240000) * (2757296166711121096409863946240000 : Int) = (-1736408632366229009962339576043649 : Int) * 2757296166711121096409863946240000 * 1077068815121531678285103104 := rfl
  have hBridge57 : ((q11EdgeS001G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P04AtanValue.lo)) = N3.frac (-1736408632366229009962339576043649) (2757296166711121096409863946240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((276433646777 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-273322167111 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P04LogValue.hi) - (1 : Rat)) = N3.frac (-273322167111) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8268053642781438227779 : Int) * (-273322167111 : Int) * (2757296166711121096409863946240000 : Int) = (-2259842339435020558141935520376469 : Int) * 5015492509685138605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2259842339435020558141935520376469) (2757296166711121096409863946240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4308275260486126713140412416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (127470992810000000 : Int) * (821259329677 : Int) * (4308275260486126713140412416 : Int) = (817865172721892864237265625 : Int) * 1003098501937027721 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G032082Y * q11EdgeS001G032082P04AtanValue.hi) = N3.frac (817865172721892864237265625) (4308275260486126713140412416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4308275260486126713140412416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2259842339435020558141935520376469 : Int) * 4308275260486126713140412416 + (817865172721892864237265625 : Int) * 2757296166711121096409863946240000) * (2757296166711121096409863946240000 : Int) = (-1736408628893009125030085520376469 : Int) * 2757296166711121096409863946240000 * 4308275260486126713140412416 := rfl
  have hBridge77 : ((q11EdgeS001G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P04AtanValue.hi)) = N3.frac (-1736408628893009125030085520376469) (2757296166711121096409863946240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2757296166711121096409863946240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-692417994450 : Int) * 2757296166711121096409863946240000 ≤ (-1736408632366229009962339576043649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1496904772718181139845172351205376 rfl
  have hInt80 : (-1736408632366229009962339576043649 : Int) * 1099511627776 < ((-692417994450 : Int)+1) * 2757296166711121096409863946240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260391393992939956564691595034623 rfl
  have hBridge81 : (rdn ((q11EdgeS001G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P04AtanValue.lo))) = N3.frac (-692417994450) 1099511627776 := root129_rdn_cert (-692417994450 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2757296166711121096409863946240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-692417993064 : Int)-1) * 2757296166711121096409863946240000 < (-1736408628893009125030085520376469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1487363183649534843582406308397055 rfl
  have hInt84 : (-1736408628893009125030085520376469 : Int) * 1099511627776 ≤ (-692417993064 : Int) * 2757296166711121096409863946240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269932983061586252827457637842944 rfl
  have hBridge85 : (rup ((q11EdgeS001G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P04AtanValue.hi))) = N3.frac (-692417993064) 1099511627776 := root129_rup_cert (-692417993064 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G032082P04.g.lo = N3.frac (-346208997225) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-692417994450 : Int) * 549755813888 = (-346208997225 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P04AtanValue.lo))) = q11EdgeS001G032082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G032082P04.g.hi = N3.frac (-86552249133) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-692417993064 : Int) * 137438953472 = (-86552249133 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P04AtanValue.hi))) = q11EdgeS001G032082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G032082P04.l.lo = N3.frac (276433646357) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (276433646357 : Int) * 549755813888 = (276433646357 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P04LogValue.lo) = q11EdgeS001G032082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G032082P04.l.hi = N3.frac (276433646777) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (276433646777 : Int) * 549755813888 = (276433646777 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P04LogValue.hi) = q11EdgeS001G032082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G032082P04.a.lo = N3.frac (205314832419) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (205314832419 : Int) * 137438953472 = (205314832419 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G032082P04AtanValue.lo = q11EdgeS001G032082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G032082P04.a.hi = N3.frac (821259329677) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (821259329677 : Int) * 549755813888 = (821259329677 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G032082P04AtanValue.hi = q11EdgeS001G032082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G032082P04_exact : edge (q11EdgeS001G032082X - pinnedEdge 4) q11EdgeS001G032082Y = q11EdgeS001G032082P04 := by
  rw [q11EdgeS001G032082P04U_exact]
  exact q11EdgeS001G032082P04AtU_exact

end Li2Lean.P0.Q11Data
end
