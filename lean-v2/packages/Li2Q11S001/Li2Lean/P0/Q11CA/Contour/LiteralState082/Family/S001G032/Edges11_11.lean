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
def q11EdgeS001G032082F02U : Rat := ((24568404299258138694029 : Rat) / 5015492509685138605000)
def q11EdgeS001G032082F02LogArgument : Rat := ((604012711162004969793709794046696997680252841 : Rat) / 25155165114707730163477834798061346025000000)
def q11EdgeS001G032082F02AtanArgument : Rat := ((24568404299258138694029 : Rat) / 637354964050000000000)
theorem q11EdgeS001G032082F02U_exact : q11EdgeS001G032082X + frequencyEdge 2 = q11EdgeS001G032082F02U := by
  have hBridge1 : q11EdgeS001G032082X = N3.frac (12029673025045292181529) (5015492509685138605000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029673025045292181529 : Int) * 2 + (5 : Int) * 5015492509685138605000) * (5015492509685138605000 : Int) = (24568404299258138694029 : Int) * 5015492509685138605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G032082X + frequencyEdge 2) = N3.frac (24568404299258138694029) (5015492509685138605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G032082F02U = N3.frac (24568404299258138694029) (5015492509685138605000) := rfl
  have hInt9 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24568404299258138694029 : Int) * 5015492509685138605000 = (24568404299258138694029 : Int) * 5015492509685138605000 := rfl
  have hBridge12 : (q11EdgeS001G032082X + frequencyEdge 2) = q11EdgeS001G032082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G032082F02LogArgument_exact : q11EdgeS001G032082F02U ^ 2 + q11EdgeS001G032082Y ^ 2 = q11EdgeS001G032082F02LogArgument := by
  have hBridge1 : q11EdgeS001G032082F02U = N3.frac (24568404299258138694029) (5015492509685138605000) := rfl
  have hInt2 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24568404299258138694029 : Int) * (24568404299258138694029 : Int) * (25155165114707730163477834798061346025000000 : Int) = (603606489811805793001307294046696997680252841 : Int) * 5015492509685138605000 * 5015492509685138605000 := rfl
  have hBridge6 : (q11EdgeS001G032082F02U * q11EdgeS001G032082F02U) = N3.frac (603606489811805793001307294046696997680252841) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F02U ^ 2) = (q11EdgeS001G032082F02U * q11EdgeS001G032082F02U) := pow_two q11EdgeS001G032082F02U
  have hBridge8 : (q11EdgeS001G032082F02U ^ 2) = N3.frac (603606489811805793001307294046696997680252841) (25155165114707730163477834798061346025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((603606489811805793001307294046696997680252841 : Int) * 1006206604588309206539113391922453841 + (16248854007967071696100000000000000 : Int) * 25155165114707730163477834798061346025000000) * (25155165114707730163477834798061346025000000 : Int) = (604012711162004969793709794046696997680252841 : Int) * 25155165114707730163477834798061346025000000 * 1006206604588309206539113391922453841 := rfl
  have hBridge21 : ((q11EdgeS001G032082F02U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = N3.frac (604012711162004969793709794046696997680252841) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G032082F02LogArgument = N3.frac (604012711162004969793709794046696997680252841) (25155165114707730163477834798061346025000000) := rfl
  have hInt23 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (604012711162004969793709794046696997680252841 : Int) * 25155165114707730163477834798061346025000000 = (604012711162004969793709794046696997680252841 : Int) * 25155165114707730163477834798061346025000000 := rfl
  have hBridge26 : ((q11EdgeS001G032082F02U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = q11EdgeS001G032082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G032082F02AtanArgument_exact : q11EdgeS001G032082F02U / q11EdgeS001G032082Y = q11EdgeS001G032082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G032082F02U = N3.frac (24568404299258138694029) (5015492509685138605000) := rfl
  have hBridge2 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (127470992810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24568404299258138694029 : Int) * 1003098501937027721 * (637354964050000000000 : Int) = (24568404299258138694029 : Int) * 5015492509685138605000 * (127470992810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G032082F02U / q11EdgeS001G032082Y) = N3.frac (24568404299258138694029) (637354964050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G032082F02AtanArgument = N3.frac (24568404299258138694029) (637354964050000000000) := rfl
  have hInt10 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24568404299258138694029 : Int) * 637354964050000000000 = (24568404299258138694029 : Int) * 637354964050000000000 := rfl
  have hBridge13 : (q11EdgeS001G032082F02U / q11EdgeS001G032082Y) = q11EdgeS001G032082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G032082F02LogK : Int := 5
def q11EdgeS001G032082F02LogDown : Rat := ((206257031427 : Rat) / 274877906944)
def q11EdgeS001G032082F02LogUp : Rat := ((825028125709 : Rat) / 1099511627776)
def q11EdgeS001G032082F02LogY : Rat := ((-68620875517 : Rat) / 481134938371)
theorem q11EdgeS001G032082F02LogK_exact : logRed q11EdgeS001G032082F02LogArgument = q11EdgeS001G032082F02LogK := by
  have hBridge1 : q11EdgeS001G032082F02LogArgument = N3.frac (604012711162004969793709794046696997680252841) (25155165114707730163477834798061346025000000) := rfl
  have hInt2 : (25155165114707730163477834798061346025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2388530777741575864031442922858269253468761 : Int) * 604012711162004969793709794046696997680252841 + (-57352155876490809381331508456873287032828191 : Int) * 25155165114707730163477834798061346025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G032082F02LogArgument.num = (604012711162004969793709794046696997680252841 : Int) ∧ q11EdgeS001G032082F02LogArgument.den = (25155165114707730163477834798061346025000000 : Nat) := N3.canonical hInt2 (2388530777741575864031442922858269253468761) (-57352155876490809381331508456873287032828191) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 604012711162004969793709794046696997680252841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (604012711162004969793709794046696997680252841 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 604012711162004969793709794046696997680252841 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25155165114707730163477834798061346025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25155165114707730163477834798061346025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25155165114707730163477834798061346025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (402482641835323682615645356768981536400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (604012711162004969793709794046696997680252841 : Int) * 1 * (402482641835323682615645356768981536400000000 : Int) = (604012711162004969793709794046696997680252841 : Int) * 25155165114707730163477834798061346025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G032082F02LogArgument / pow2z (4 : Int)) = N3.frac (604012711162004969793709794046696997680252841) (402482641835323682615645356768981536400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (402482641835323682615645356768981536400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402482641835323682615645356768981536399999999 rfl
  have hInt41 : (4 : Int) * 402482641835323682615645356768981536400000000 < (604012711162004969793709794046696997680252841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202107566144720178918547955064164847440758522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G032082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G032082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G032082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 604012711162004969793709794046696997680252841 : Int) - (Nat.log2 25155165114707730163477834798061346025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G032082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G032082F02LogDown_exact : rdn (q11EdgeS001G032082F02LogArgument / pow2z q11EdgeS001G032082F02LogK) = q11EdgeS001G032082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G032082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G032082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F02LogArgument = N3.frac (604012711162004969793709794046696997680252841) (25155165114707730163477834798061346025000000) := rfl
  have hInt10 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (804965283670647365231290713537963072800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (604012711162004969793709794046696997680252841 : Int) * 1 * (804965283670647365231290713537963072800000000 : Int) = (604012711162004969793709794046696997680252841 : Int) * 25155165114707730163477834798061346025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F02LogArgument / pow2z q11EdgeS001G032082F02LogK) = N3.frac (604012711162004969793709794046696997680252841) (804965283670647365231290713537963072800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (804965283670647365231290713537963072800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (825028125708 : Int) * 804965283670647365231290713537963072800000000 ≤ (604012711162004969793709794046696997680252841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328274669903263274145914619366541636758511616 rfl
  have hInt18 : (604012711162004969793709794046696997680252841 : Int) * 1099511627776 < ((825028125708 : Int)+1) * 804965283670647365231290713537963072800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 476690613767384091085376094171421436041488383 rfl
  have hBridge19 : (rdn (q11EdgeS001G032082F02LogArgument / pow2z q11EdgeS001G032082F02LogK)) = N3.frac (825028125708) 1099511627776 := root129_rdn_cert (825028125708 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082F02LogDown = N3.frac (206257031427) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825028125708 : Int) * 274877906944 = (206257031427 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G032082F02LogArgument / pow2z q11EdgeS001G032082F02LogK)) = q11EdgeS001G032082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082F02LogUp_exact : rup (q11EdgeS001G032082F02LogArgument / pow2z q11EdgeS001G032082F02LogK) = q11EdgeS001G032082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G032082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G032082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F02LogArgument = N3.frac (604012711162004969793709794046696997680252841) (25155165114707730163477834798061346025000000) := rfl
  have hInt10 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (804965283670647365231290713537963072800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (604012711162004969793709794046696997680252841 : Int) * 1 * (804965283670647365231290713537963072800000000 : Int) = (604012711162004969793709794046696997680252841 : Int) * 25155165114707730163477834798061346025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F02LogArgument / pow2z q11EdgeS001G032082F02LogK) = N3.frac (604012711162004969793709794046696997680252841) (804965283670647365231290713537963072800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (804965283670647365231290713537963072800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((825028125709 : Int)-1) * 804965283670647365231290713537963072800000000 < (604012711162004969793709794046696997680252841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 328274669903263274145914619366541636758511615 rfl
  have hInt18 : (604012711162004969793709794046696997680252841 : Int) * 1099511627776 ≤ (825028125709 : Int) * 804965283670647365231290713537963072800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 476690613767384091085376094171421436041488384 rfl
  have hBridge19 : (rup (q11EdgeS001G032082F02LogArgument / pow2z q11EdgeS001G032082F02LogK)) = N3.frac (825028125709) 1099511627776 := root129_rup_cert (825028125709 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082F02LogUp = N3.frac (825028125709) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825028125709 : Int) * 1099511627776 = (825028125709 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G032082F02LogArgument / pow2z q11EdgeS001G032082F02LogK)) = q11EdgeS001G032082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082F02LogY_exact : logCoordinate q11EdgeS001G032082F02LogDown = q11EdgeS001G032082F02LogY := by
  have hBridge1 : q11EdgeS001G032082F02LogDown = N3.frac (206257031427) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((206257031427 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-68620875517 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G032082F02LogDown - (1 : Rat)) = N3.frac (-68620875517) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((206257031427 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (481134938371 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G032082F02LogDown + (1 : Rat)) = N3.frac (481134938371) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-68620875517 : Int) * 274877906944 * (481134938371 : Int) = (-68620875517 : Int) * 274877906944 * (481134938371 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G032082F02LogDown - (1 : Rat)) / (q11EdgeS001G032082F02LogDown + (1 : Rat))) = N3.frac (-68620875517) (481134938371) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G032082F02LogDown = ((q11EdgeS001G032082F02LogDown - (1 : Rat)) / (q11EdgeS001G032082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G032082F02LogDown = N3.frac (-68620875517) (481134938371) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G032082F02LogY = N3.frac (-68620875517) (481134938371) := rfl
  have hInt23 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-68620875517 : Int) * 481134938371 = (-68620875517 : Int) * 481134938371 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G032082F02LogDown = q11EdgeS001G032082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G032082F02LogH0 : Rat := ((2319226574762936139001500637422923682278960301144693011674910931934769805742642157343687802712342069034404221493253814348 : Rat) / 2303414992220946525218579365805316036018279789181768602095208964921369219790244574625764265524675842654885102503711556465)
def q11EdgeS001G032082F02LogH1 : Rat := ((3357861893458334812446056447897565077136646504963797332365399640244746599562132048400150116887747 : Rat) / 9950350961870622420778305988300904973093864018171444663133203386049812103892091555352754761677865)
def q11EdgeS001G032082F02LogH2 : Rat := ((8723671694848133697905370216845050605985815021527334017425743058839519328 : Rat) / 42983780429828210425031475704747659410848873591843843940582791805471743265)
def q11EdgeS001G032082F02LogH3 : Rat := ((5390543111290051163737280172744891285400711053215 : Rat) / 37136486685135796075439315206782608292447290398533)
def q11EdgeS001G032082F02LogH4 : Rat := ((2588778539144402139625652 : Rat) / 22917592063205330845230459)
def q11EdgeS001G032082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082F02LogP1 : Rat := ((4708824556719610017289 : Rat) / 231490828921265968133641)
def q11EdgeS001G032082F02LogP2 : Rat := ((22173028705965631776825894074350674878909521 : Rat) / 53588003874654828391687323530710834476835916881)
def q11EdgeS001G032082F02LogP3 : Rat := ((104408902067499804173221103334318837049367850788058574388276708569 : Rat) / 12405131437179858708522792411182585688556673475279608640860834575893721)
def q11EdgeS001G032082F02LogP4 : Rat := ((491643201995575939237973850924149769952654753943888139497985646822855315216254104449441 : Rat) / 2871674159270020900657519765743406918641807797452076381856624353838329611512869135743940768161)
def q11EdgeS001G032082F02LogP5 : Rat := ((2315061582701027559134590917854070506523668987344373577582277711295031985416286538670430802149875449836385449 : Rat) / 664766231521196688374770379741793949788825335983194401759079066355373512204976789213784780815202263392463233045804201)
def q11EdgeS001G032082F02LogP6 : Rat := ((10901218830940764882438289968152734465948920778801361957827598189718382820378661253228790104216917787139267995358243629176158027761 : Rat) / 153887285973708026807660973097003734943649683701946520129385098582961318489502678885756735601864385068899956970303226393753002500205887225841)
theorem q11EdgeS001G032082F02LogH6_exact : hsum (q11EdgeS001G032082F02LogY ^ 2) 6 0 = q11EdgeS001G032082F02LogH6 := by
  have hBridge1 : q11EdgeS001G032082F02LogY = N3.frac (-68620875517) (481134938371) := rfl
  have hInt2 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68620875517 : Int) * (-68620875517 : Int) * (231490828921265968133641 : Int) = (4708824556719610017289 : Int) * 481134938371 * 481134938371 := rfl
  have hBridge6 : (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) = N3.frac (4708824556719610017289) (231490828921265968133641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F02LogY ^ 2) = (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) := pow_two q11EdgeS001G032082F02LogY
  have hBridge8 : (q11EdgeS001G032082F02LogY ^ 2) = N3.frac (4708824556719610017289) (231490828921265968133641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G032082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G032082F02LogH5_exact : hsum (q11EdgeS001G032082F02LogY ^ 2) 5 1 = q11EdgeS001G032082F02LogH5 := by
  have hBridge1 : q11EdgeS001G032082F02LogY = N3.frac (-68620875517) (481134938371) := rfl
  have hInt2 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68620875517 : Int) * (-68620875517 : Int) * (231490828921265968133641 : Int) = (4708824556719610017289 : Int) * 481134938371 * 481134938371 := rfl
  have hBridge6 : (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) = N3.frac (4708824556719610017289) (231490828921265968133641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F02LogY ^ 2) = (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) := pow_two q11EdgeS001G032082F02LogY
  have hBridge8 : (q11EdgeS001G032082F02LogY ^ 2) = N3.frac (4708824556719610017289) (231490828921265968133641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4708824556719610017289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 231490828921265968133641 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G032082F02LogY ^ 2) * q11EdgeS001G032082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082F02LogY ^ 2) * q11EdgeS001G032082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082F02LogY ^ 2) * q11EdgeS001G032082F02LogH6)) = q11EdgeS001G032082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F02LogY ^ 2) 5 0 q11EdgeS001G032082F02LogH6 q11EdgeS001G032082F02LogH5 q11EdgeS001G032082F02LogH6_exact hBridge32
theorem q11EdgeS001G032082F02LogH4_exact : hsum (q11EdgeS001G032082F02LogY ^ 2) 4 2 = q11EdgeS001G032082F02LogH4 := by
  have hBridge1 : q11EdgeS001G032082F02LogY = N3.frac (-68620875517) (481134938371) := rfl
  have hInt2 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68620875517 : Int) * (-68620875517 : Int) * (231490828921265968133641 : Int) = (4708824556719610017289 : Int) * 481134938371 * 481134938371 := rfl
  have hBridge6 : (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) = N3.frac (4708824556719610017289) (231490828921265968133641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F02LogY ^ 2) = (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) := pow_two q11EdgeS001G032082F02LogY
  have hBridge8 : (q11EdgeS001G032082F02LogY ^ 2) = N3.frac (4708824556719610017289) (231490828921265968133641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F02LogH4 = N3.frac (2588778539144402139625652) (22917592063205330845230459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2546399118133925649470051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4708824556719610017289 : Int) * (1 : Int) * (2546399118133925649470051 : Int) = (4708824556719610017289 : Int) * 231490828921265968133641 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G032082F02LogY ^ 2) * q11EdgeS001G032082F02LogH5) = N3.frac (4708824556719610017289) (2546399118133925649470051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2546399118133925649470051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22917592063205330845230459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2546399118133925649470051 + (4708824556719610017289 : Int) * 9) * (22917592063205330845230459 : Int) = (2588778539144402139625652 : Int) * 9 * 2546399118133925649470051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082F02LogY ^ 2) * q11EdgeS001G032082F02LogH5)) = N3.frac (2588778539144402139625652) (22917592063205330845230459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22917592063205330845230459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22917592063205330845230459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2588778539144402139625652 : Int) * 22917592063205330845230459 = (2588778539144402139625652 : Int) * 22917592063205330845230459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082F02LogY ^ 2) * q11EdgeS001G032082F02LogH5)) = q11EdgeS001G032082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F02LogY ^ 2) 4 1 q11EdgeS001G032082F02LogH5 q11EdgeS001G032082F02LogH4 q11EdgeS001G032082F02LogH5_exact hBridge32
theorem q11EdgeS001G032082F02LogH3_exact : hsum (q11EdgeS001G032082F02LogY ^ 2) 3 3 = q11EdgeS001G032082F02LogH3 := by
  have hBridge1 : q11EdgeS001G032082F02LogY = N3.frac (-68620875517) (481134938371) := rfl
  have hInt2 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68620875517 : Int) * (-68620875517 : Int) * (231490828921265968133641 : Int) = (4708824556719610017289 : Int) * 481134938371 * 481134938371 := rfl
  have hBridge6 : (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) = N3.frac (4708824556719610017289) (231490828921265968133641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F02LogY ^ 2) = (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) := pow_two q11EdgeS001G032082F02LogY
  have hBridge8 : (q11EdgeS001G032082F02LogY ^ 2) = N3.frac (4708824556719610017289) (231490828921265968133641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F02LogH3 = N3.frac (5390543111290051163737280172744891285400711053215) (37136486685135796075439315206782608292447290398533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F02LogH4 = N3.frac (2588778539144402139625652) (22917592063205330845230459) := rfl
  have hInt19 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22917592063205330845230459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5305212383590828010777045029540372613206755771219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4708824556719610017289 : Int) * (2588778539144402139625652 : Int) * (5305212383590828010777045029540372613206755771219 : Int) = (12190103957031878994319306172074096027707897428 : Int) * 231490828921265968133641 * 22917592063205330845230459 := rfl
  have hBridge23 : ((q11EdgeS001G032082F02LogY ^ 2) * q11EdgeS001G032082F02LogH4) = N3.frac (12190103957031878994319306172074096027707897428) (5305212383590828010777045029540372613206755771219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5305212383590828010777045029540372613206755771219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37136486685135796075439315206782608292447290398533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5305212383590828010777045029540372613206755771219 + (12190103957031878994319306172074096027707897428 : Int) * 7) * (37136486685135796075439315206782608292447290398533 : Int) = (5390543111290051163737280172744891285400711053215 : Int) * 7 * 5305212383590828010777045029540372613206755771219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082F02LogY ^ 2) * q11EdgeS001G032082F02LogH4)) = N3.frac (5390543111290051163737280172744891285400711053215) (37136486685135796075439315206782608292447290398533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37136486685135796075439315206782608292447290398533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37136486685135796075439315206782608292447290398533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5390543111290051163737280172744891285400711053215 : Int) * 37136486685135796075439315206782608292447290398533 = (5390543111290051163737280172744891285400711053215 : Int) * 37136486685135796075439315206782608292447290398533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082F02LogY ^ 2) * q11EdgeS001G032082F02LogH4)) = q11EdgeS001G032082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F02LogY ^ 2) 3 2 q11EdgeS001G032082F02LogH4 q11EdgeS001G032082F02LogH3 q11EdgeS001G032082F02LogH4_exact hBridge32
theorem q11EdgeS001G032082F02LogH2_exact : hsum (q11EdgeS001G032082F02LogY ^ 2) 2 4 = q11EdgeS001G032082F02LogH2 := by
  have hBridge1 : q11EdgeS001G032082F02LogY = N3.frac (-68620875517) (481134938371) := rfl
  have hInt2 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68620875517 : Int) * (-68620875517 : Int) * (231490828921265968133641 : Int) = (4708824556719610017289 : Int) * 481134938371 * 481134938371 := rfl
  have hBridge6 : (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) = N3.frac (4708824556719610017289) (231490828921265968133641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F02LogY ^ 2) = (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) := pow_two q11EdgeS001G032082F02LogY
  have hBridge8 : (q11EdgeS001G032082F02LogY ^ 2) = N3.frac (4708824556719610017289) (231490828921265968133641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F02LogH2 = N3.frac (8723671694848133697905370216845050605985815021527334017425743058839519328) (42983780429828210425031475704747659410848873591843843940582791805471743265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F02LogH3 = N3.frac (5390543111290051163737280172744891285400711053215) (37136486685135796075439315206782608292447290398533) := rfl
  have hInt19 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37136486685135796075439315206782608292447290398533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8596756085965642085006295140949531882169774718368768788116558361094348653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4708824556719610017289 : Int) * (5390543111290051163737280172744891285400711053215 : Int) * (8596756085965642085006295140949531882169774718368768788116558361094348653 : Int) = (25383121776498322579815015179103744763208060631713045861836939549034135 : Int) * 231490828921265968133641 * 37136486685135796075439315206782608292447290398533 := rfl
  have hBridge23 : ((q11EdgeS001G032082F02LogY ^ 2) * q11EdgeS001G032082F02LogH3) = N3.frac (25383121776498322579815015179103744763208060631713045861836939549034135) (8596756085965642085006295140949531882169774718368768788116558361094348653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8596756085965642085006295140949531882169774718368768788116558361094348653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42983780429828210425031475704747659410848873591843843940582791805471743265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8596756085965642085006295140949531882169774718368768788116558361094348653 + (25383121776498322579815015179103744763208060631713045861836939549034135 : Int) * 5) * (42983780429828210425031475704747659410848873591843843940582791805471743265 : Int) = (8723671694848133697905370216845050605985815021527334017425743058839519328 : Int) * 5 * 8596756085965642085006295140949531882169774718368768788116558361094348653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082F02LogY ^ 2) * q11EdgeS001G032082F02LogH3)) = N3.frac (8723671694848133697905370216845050605985815021527334017425743058839519328) (42983780429828210425031475704747659410848873591843843940582791805471743265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42983780429828210425031475704747659410848873591843843940582791805471743265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42983780429828210425031475704747659410848873591843843940582791805471743265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8723671694848133697905370216845050605985815021527334017425743058839519328 : Int) * 42983780429828210425031475704747659410848873591843843940582791805471743265 = (8723671694848133697905370216845050605985815021527334017425743058839519328 : Int) * 42983780429828210425031475704747659410848873591843843940582791805471743265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082F02LogY ^ 2) * q11EdgeS001G032082F02LogH3)) = q11EdgeS001G032082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F02LogY ^ 2) 2 3 q11EdgeS001G032082F02LogH3 q11EdgeS001G032082F02LogH2 q11EdgeS001G032082F02LogH3_exact hBridge32
theorem q11EdgeS001G032082F02LogH1_exact : hsum (q11EdgeS001G032082F02LogY ^ 2) 1 5 = q11EdgeS001G032082F02LogH1 := by
  have hBridge1 : q11EdgeS001G032082F02LogY = N3.frac (-68620875517) (481134938371) := rfl
  have hInt2 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68620875517 : Int) * (-68620875517 : Int) * (231490828921265968133641 : Int) = (4708824556719610017289 : Int) * 481134938371 * 481134938371 := rfl
  have hBridge6 : (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) = N3.frac (4708824556719610017289) (231490828921265968133641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F02LogY ^ 2) = (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) := pow_two q11EdgeS001G032082F02LogY
  have hBridge8 : (q11EdgeS001G032082F02LogY ^ 2) = N3.frac (4708824556719610017289) (231490828921265968133641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F02LogH1 = N3.frac (3357861893458334812446056447897565077136646504963797332365399640244746599562132048400150116887747) (9950350961870622420778305988300904973093864018171444663133203386049812103892091555352754761677865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F02LogH2 = N3.frac (8723671694848133697905370216845050605985815021527334017425743058839519328) (42983780429828210425031475704747659410848873591843843940582791805471743265) := rfl
  have hInt19 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42983780429828210425031475704747659410848873591843843940582791805471743265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9950350961870622420778305988300904973093864018171444663133203386049812103892091555352754761677865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4708824556719610017289 : Int) * (8723671694848133697905370216845050605985815021527334017425743058839519328 : Int) * (9950350961870622420778305988300904973093864018171444663133203386049812103892091555352754761677865 : Int) = (41078239501460672186621118463930086105358498906649111320998511561475898264768196615898529661792 : Int) * 231490828921265968133641 * 42983780429828210425031475704747659410848873591843843940582791805471743265 := rfl
  have hBridge23 : ((q11EdgeS001G032082F02LogY ^ 2) * q11EdgeS001G032082F02LogH2) = N3.frac (41078239501460672186621118463930086105358498906649111320998511561475898264768196615898529661792) (9950350961870622420778305988300904973093864018171444663133203386049812103892091555352754761677865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9950350961870622420778305988300904973093864018171444663133203386049812103892091555352754761677865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9950350961870622420778305988300904973093864018171444663133203386049812103892091555352754761677865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9950350961870622420778305988300904973093864018171444663133203386049812103892091555352754761677865 + (41078239501460672186621118463930086105358498906649111320998511561475898264768196615898529661792 : Int) * 3) * (9950350961870622420778305988300904973093864018171444663133203386049812103892091555352754761677865 : Int) = (3357861893458334812446056447897565077136646504963797332365399640244746599562132048400150116887747 : Int) * 3 * 9950350961870622420778305988300904973093864018171444663133203386049812103892091555352754761677865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082F02LogY ^ 2) * q11EdgeS001G032082F02LogH2)) = N3.frac (3357861893458334812446056447897565077136646504963797332365399640244746599562132048400150116887747) (9950350961870622420778305988300904973093864018171444663133203386049812103892091555352754761677865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9950350961870622420778305988300904973093864018171444663133203386049812103892091555352754761677865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9950350961870622420778305988300904973093864018171444663133203386049812103892091555352754761677865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3357861893458334812446056447897565077136646504963797332365399640244746599562132048400150116887747 : Int) * 9950350961870622420778305988300904973093864018171444663133203386049812103892091555352754761677865 = (3357861893458334812446056447897565077136646504963797332365399640244746599562132048400150116887747 : Int) * 9950350961870622420778305988300904973093864018171444663133203386049812103892091555352754761677865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082F02LogY ^ 2) * q11EdgeS001G032082F02LogH2)) = q11EdgeS001G032082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F02LogY ^ 2) 1 4 q11EdgeS001G032082F02LogH2 q11EdgeS001G032082F02LogH1 q11EdgeS001G032082F02LogH2_exact hBridge32
theorem q11EdgeS001G032082F02LogH0_exact : hsum (q11EdgeS001G032082F02LogY ^ 2) 0 6 = q11EdgeS001G032082F02LogH0 := by
  have hBridge1 : q11EdgeS001G032082F02LogY = N3.frac (-68620875517) (481134938371) := rfl
  have hInt2 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68620875517 : Int) * (-68620875517 : Int) * (231490828921265968133641 : Int) = (4708824556719610017289 : Int) * 481134938371 * 481134938371 := rfl
  have hBridge6 : (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) = N3.frac (4708824556719610017289) (231490828921265968133641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F02LogY ^ 2) = (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) := pow_two q11EdgeS001G032082F02LogY
  have hBridge8 : (q11EdgeS001G032082F02LogY ^ 2) = N3.frac (4708824556719610017289) (231490828921265968133641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F02LogH0 = N3.frac (2319226574762936139001500637422923682278960301144693011674910931934769805742642157343687802712342069034404221493253814348) (2303414992220946525218579365805316036018279789181768602095208964921369219790244574625764265524675842654885102503711556465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F02LogH1 = N3.frac (3357861893458334812446056447897565077136646504963797332365399640244746599562132048400150116887747) (9950350961870622420778305988300904973093864018171444663133203386049812103892091555352754761677865) := rfl
  have hInt19 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9950350961870622420778305988300904973093864018171444663133203386049812103892091555352754761677865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2303414992220946525218579365805316036018279789181768602095208964921369219790244574625764265524675842654885102503711556465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4708824556719610017289 : Int) * (3357861893458334812446056447897565077136646504963797332365399640244746599562132048400150116887747 : Int) * (2303414992220946525218579365805316036018279789181768602095208964921369219790244574625764265524675842654885102503711556465 : Int) = (15811582541989613782921271617607646260680511962924409579701967013400585952397582717923537187666226379519118989542257883 : Int) * 231490828921265968133641 * 9950350961870622420778305988300904973093864018171444663133203386049812103892091555352754761677865 := rfl
  have hBridge23 : ((q11EdgeS001G032082F02LogY ^ 2) * q11EdgeS001G032082F02LogH1) = N3.frac (15811582541989613782921271617607646260680511962924409579701967013400585952397582717923537187666226379519118989542257883) (2303414992220946525218579365805316036018279789181768602095208964921369219790244574625764265524675842654885102503711556465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2303414992220946525218579365805316036018279789181768602095208964921369219790244574625764265524675842654885102503711556465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2303414992220946525218579365805316036018279789181768602095208964921369219790244574625764265524675842654885102503711556465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2303414992220946525218579365805316036018279789181768602095208964921369219790244574625764265524675842654885102503711556465 + (15811582541989613782921271617607646260680511962924409579701967013400585952397582717923537187666226379519118989542257883 : Int) * 1) * (2303414992220946525218579365805316036018279789181768602095208964921369219790244574625764265524675842654885102503711556465 : Int) = (2319226574762936139001500637422923682278960301144693011674910931934769805742642157343687802712342069034404221493253814348 : Int) * 1 * 2303414992220946525218579365805316036018279789181768602095208964921369219790244574625764265524675842654885102503711556465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082F02LogY ^ 2) * q11EdgeS001G032082F02LogH1)) = N3.frac (2319226574762936139001500637422923682278960301144693011674910931934769805742642157343687802712342069034404221493253814348) (2303414992220946525218579365805316036018279789181768602095208964921369219790244574625764265524675842654885102503711556465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2303414992220946525218579365805316036018279789181768602095208964921369219790244574625764265524675842654885102503711556465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2303414992220946525218579365805316036018279789181768602095208964921369219790244574625764265524675842654885102503711556465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2319226574762936139001500637422923682278960301144693011674910931934769805742642157343687802712342069034404221493253814348 : Int) * 2303414992220946525218579365805316036018279789181768602095208964921369219790244574625764265524675842654885102503711556465 = (2319226574762936139001500637422923682278960301144693011674910931934769805742642157343687802712342069034404221493253814348 : Int) * 2303414992220946525218579365805316036018279789181768602095208964921369219790244574625764265524675842654885102503711556465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082F02LogY ^ 2) * q11EdgeS001G032082F02LogH1)) = q11EdgeS001G032082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F02LogY ^ 2) 0 5 q11EdgeS001G032082F02LogH1 q11EdgeS001G032082F02LogH0 q11EdgeS001G032082F02LogH1_exact hBridge32
theorem q11EdgeS001G032082F02LogP0_exact : (q11EdgeS001G032082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G032082F02LogP0 := by
  have hBridge1 : q11EdgeS001G032082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G032082F02LogP1_exact : (q11EdgeS001G032082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G032082F02LogP1 := by
  have hBridge1 : q11EdgeS001G032082F02LogP1 = N3.frac (4708824556719610017289) (231490828921265968133641) := rfl
  have hBridge2 : q11EdgeS001G032082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082F02LogY = N3.frac (-68620875517) (481134938371) := rfl
  have hInt4 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68620875517 : Int) * (-68620875517 : Int) * (231490828921265968133641 : Int) = (4708824556719610017289 : Int) * 481134938371 * 481134938371 := rfl
  have hBridge8 : (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) = N3.frac (4708824556719610017289) (231490828921265968133641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F02LogY ^ 2) = (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) := pow_two q11EdgeS001G032082F02LogY
  have hBridge10 : (q11EdgeS001G032082F02LogY ^ 2) = N3.frac (4708824556719610017289) (231490828921265968133641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4708824556719610017289 : Int) * (231490828921265968133641 : Int) = (4708824556719610017289 : Int) * 1 * 231490828921265968133641 := rfl
  have hBridge15 : (q11EdgeS001G032082F02LogP0 * (q11EdgeS001G032082F02LogY ^ 2)) = N3.frac (4708824556719610017289) (231490828921265968133641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4708824556719610017289 : Int) * 231490828921265968133641 = (4708824556719610017289 : Int) * 231490828921265968133641 := rfl
  have hBridge19 : (q11EdgeS001G032082F02LogP0 * (q11EdgeS001G032082F02LogY ^ 2)) = q11EdgeS001G032082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F02LogY ^ 2) 0 q11EdgeS001G032082F02LogP0 q11EdgeS001G032082F02LogP1 q11EdgeS001G032082F02LogP0_exact hBridge19
theorem q11EdgeS001G032082F02LogP2_exact : (q11EdgeS001G032082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G032082F02LogP2 := by
  have hBridge1 : q11EdgeS001G032082F02LogP2 = N3.frac (22173028705965631776825894074350674878909521) (53588003874654828391687323530710834476835916881) := rfl
  have hBridge2 : q11EdgeS001G032082F02LogP1 = N3.frac (4708824556719610017289) (231490828921265968133641) := rfl
  have hBridge3 : q11EdgeS001G032082F02LogY = N3.frac (-68620875517) (481134938371) := rfl
  have hInt4 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68620875517 : Int) * (-68620875517 : Int) * (231490828921265968133641 : Int) = (4708824556719610017289 : Int) * 481134938371 * 481134938371 := rfl
  have hBridge8 : (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) = N3.frac (4708824556719610017289) (231490828921265968133641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F02LogY ^ 2) = (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) := pow_two q11EdgeS001G032082F02LogY
  have hBridge10 : (q11EdgeS001G032082F02LogY ^ 2) = N3.frac (4708824556719610017289) (231490828921265968133641) := hBridge9.trans hBridge8
  have hInt11 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53588003874654828391687323530710834476835916881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4708824556719610017289 : Int) * (4708824556719610017289 : Int) * (53588003874654828391687323530710834476835916881 : Int) = (22173028705965631776825894074350674878909521 : Int) * 231490828921265968133641 * 231490828921265968133641 := rfl
  have hBridge15 : (q11EdgeS001G032082F02LogP1 * (q11EdgeS001G032082F02LogY ^ 2)) = N3.frac (22173028705965631776825894074350674878909521) (53588003874654828391687323530710834476835916881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53588003874654828391687323530710834476835916881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53588003874654828391687323530710834476835916881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22173028705965631776825894074350674878909521 : Int) * 53588003874654828391687323530710834476835916881 = (22173028705965631776825894074350674878909521 : Int) * 53588003874654828391687323530710834476835916881 := rfl
  have hBridge19 : (q11EdgeS001G032082F02LogP1 * (q11EdgeS001G032082F02LogY ^ 2)) = q11EdgeS001G032082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F02LogY ^ 2) 1 q11EdgeS001G032082F02LogP1 q11EdgeS001G032082F02LogP2 q11EdgeS001G032082F02LogP1_exact hBridge19
theorem q11EdgeS001G032082F02LogP3_exact : (q11EdgeS001G032082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G032082F02LogP3 := by
  have hBridge1 : q11EdgeS001G032082F02LogP3 = N3.frac (104408902067499804173221103334318837049367850788058574388276708569) (12405131437179858708522792411182585688556673475279608640860834575893721) := rfl
  have hBridge2 : q11EdgeS001G032082F02LogP2 = N3.frac (22173028705965631776825894074350674878909521) (53588003874654828391687323530710834476835916881) := rfl
  have hBridge3 : q11EdgeS001G032082F02LogY = N3.frac (-68620875517) (481134938371) := rfl
  have hInt4 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68620875517 : Int) * (-68620875517 : Int) * (231490828921265968133641 : Int) = (4708824556719610017289 : Int) * 481134938371 * 481134938371 := rfl
  have hBridge8 : (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) = N3.frac (4708824556719610017289) (231490828921265968133641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F02LogY ^ 2) = (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) := pow_two q11EdgeS001G032082F02LogY
  have hBridge10 : (q11EdgeS001G032082F02LogY ^ 2) = N3.frac (4708824556719610017289) (231490828921265968133641) := hBridge9.trans hBridge8
  have hInt11 : (53588003874654828391687323530710834476835916881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12405131437179858708522792411182585688556673475279608640860834575893721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22173028705965631776825894074350674878909521 : Int) * (4708824556719610017289 : Int) * (12405131437179858708522792411182585688556673475279608640860834575893721 : Int) = (104408902067499804173221103334318837049367850788058574388276708569 : Int) * 53588003874654828391687323530710834476835916881 * 231490828921265968133641 := rfl
  have hBridge15 : (q11EdgeS001G032082F02LogP2 * (q11EdgeS001G032082F02LogY ^ 2)) = N3.frac (104408902067499804173221103334318837049367850788058574388276708569) (12405131437179858708522792411182585688556673475279608640860834575893721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12405131437179858708522792411182585688556673475279608640860834575893721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12405131437179858708522792411182585688556673475279608640860834575893721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104408902067499804173221103334318837049367850788058574388276708569 : Int) * 12405131437179858708522792411182585688556673475279608640860834575893721 = (104408902067499804173221103334318837049367850788058574388276708569 : Int) * 12405131437179858708522792411182585688556673475279608640860834575893721 := rfl
  have hBridge19 : (q11EdgeS001G032082F02LogP2 * (q11EdgeS001G032082F02LogY ^ 2)) = q11EdgeS001G032082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F02LogY ^ 2) 2 q11EdgeS001G032082F02LogP2 q11EdgeS001G032082F02LogP3 q11EdgeS001G032082F02LogP2_exact hBridge19
theorem q11EdgeS001G032082F02LogP4_exact : (q11EdgeS001G032082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G032082F02LogP4 := by
  have hBridge1 : q11EdgeS001G032082F02LogP4 = N3.frac (491643201995575939237973850924149769952654753943888139497985646822855315216254104449441) (2871674159270020900657519765743406918641807797452076381856624353838329611512869135743940768161) := rfl
  have hBridge2 : q11EdgeS001G032082F02LogP3 = N3.frac (104408902067499804173221103334318837049367850788058574388276708569) (12405131437179858708522792411182585688556673475279608640860834575893721) := rfl
  have hBridge3 : q11EdgeS001G032082F02LogY = N3.frac (-68620875517) (481134938371) := rfl
  have hInt4 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68620875517 : Int) * (-68620875517 : Int) * (231490828921265968133641 : Int) = (4708824556719610017289 : Int) * 481134938371 * 481134938371 := rfl
  have hBridge8 : (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) = N3.frac (4708824556719610017289) (231490828921265968133641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F02LogY ^ 2) = (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) := pow_two q11EdgeS001G032082F02LogY
  have hBridge10 : (q11EdgeS001G032082F02LogY ^ 2) = N3.frac (4708824556719610017289) (231490828921265968133641) := hBridge9.trans hBridge8
  have hInt11 : (12405131437179858708522792411182585688556673475279608640860834575893721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2871674159270020900657519765743406918641807797452076381856624353838329611512869135743940768161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104408902067499804173221103334318837049367850788058574388276708569 : Int) * (4708824556719610017289 : Int) * (2871674159270020900657519765743406918641807797452076381856624353838329611512869135743940768161 : Int) = (491643201995575939237973850924149769952654753943888139497985646822855315216254104449441 : Int) * 12405131437179858708522792411182585688556673475279608640860834575893721 * 231490828921265968133641 := rfl
  have hBridge15 : (q11EdgeS001G032082F02LogP3 * (q11EdgeS001G032082F02LogY ^ 2)) = N3.frac (491643201995575939237973850924149769952654753943888139497985646822855315216254104449441) (2871674159270020900657519765743406918641807797452076381856624353838329611512869135743940768161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2871674159270020900657519765743406918641807797452076381856624353838329611512869135743940768161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2871674159270020900657519765743406918641807797452076381856624353838329611512869135743940768161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (491643201995575939237973850924149769952654753943888139497985646822855315216254104449441 : Int) * 2871674159270020900657519765743406918641807797452076381856624353838329611512869135743940768161 = (491643201995575939237973850924149769952654753943888139497985646822855315216254104449441 : Int) * 2871674159270020900657519765743406918641807797452076381856624353838329611512869135743940768161 := rfl
  have hBridge19 : (q11EdgeS001G032082F02LogP3 * (q11EdgeS001G032082F02LogY ^ 2)) = q11EdgeS001G032082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F02LogY ^ 2) 3 q11EdgeS001G032082F02LogP3 q11EdgeS001G032082F02LogP4 q11EdgeS001G032082F02LogP3_exact hBridge19
theorem q11EdgeS001G032082F02LogP5_exact : (q11EdgeS001G032082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G032082F02LogP5 := by
  have hBridge1 : q11EdgeS001G032082F02LogP5 = N3.frac (2315061582701027559134590917854070506523668987344373577582277711295031985416286538670430802149875449836385449) (664766231521196688374770379741793949788825335983194401759079066355373512204976789213784780815202263392463233045804201) := rfl
  have hBridge2 : q11EdgeS001G032082F02LogP4 = N3.frac (491643201995575939237973850924149769952654753943888139497985646822855315216254104449441) (2871674159270020900657519765743406918641807797452076381856624353838329611512869135743940768161) := rfl
  have hBridge3 : q11EdgeS001G032082F02LogY = N3.frac (-68620875517) (481134938371) := rfl
  have hInt4 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68620875517 : Int) * (-68620875517 : Int) * (231490828921265968133641 : Int) = (4708824556719610017289 : Int) * 481134938371 * 481134938371 := rfl
  have hBridge8 : (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) = N3.frac (4708824556719610017289) (231490828921265968133641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F02LogY ^ 2) = (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) := pow_two q11EdgeS001G032082F02LogY
  have hBridge10 : (q11EdgeS001G032082F02LogY ^ 2) = N3.frac (4708824556719610017289) (231490828921265968133641) := hBridge9.trans hBridge8
  have hInt11 : (2871674159270020900657519765743406918641807797452076381856624353838329611512869135743940768161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (664766231521196688374770379741793949788825335983194401759079066355373512204976789213784780815202263392463233045804201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (491643201995575939237973850924149769952654753943888139497985646822855315216254104449441 : Int) * (4708824556719610017289 : Int) * (664766231521196688374770379741793949788825335983194401759079066355373512204976789213784780815202263392463233045804201 : Int) = (2315061582701027559134590917854070506523668987344373577582277711295031985416286538670430802149875449836385449 : Int) * 2871674159270020900657519765743406918641807797452076381856624353838329611512869135743940768161 * 231490828921265968133641 := rfl
  have hBridge15 : (q11EdgeS001G032082F02LogP4 * (q11EdgeS001G032082F02LogY ^ 2)) = N3.frac (2315061582701027559134590917854070506523668987344373577582277711295031985416286538670430802149875449836385449) (664766231521196688374770379741793949788825335983194401759079066355373512204976789213784780815202263392463233045804201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (664766231521196688374770379741793949788825335983194401759079066355373512204976789213784780815202263392463233045804201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (664766231521196688374770379741793949788825335983194401759079066355373512204976789213784780815202263392463233045804201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2315061582701027559134590917854070506523668987344373577582277711295031985416286538670430802149875449836385449 : Int) * 664766231521196688374770379741793949788825335983194401759079066355373512204976789213784780815202263392463233045804201 = (2315061582701027559134590917854070506523668987344373577582277711295031985416286538670430802149875449836385449 : Int) * 664766231521196688374770379741793949788825335983194401759079066355373512204976789213784780815202263392463233045804201 := rfl
  have hBridge19 : (q11EdgeS001G032082F02LogP4 * (q11EdgeS001G032082F02LogY ^ 2)) = q11EdgeS001G032082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F02LogY ^ 2) 4 q11EdgeS001G032082F02LogP4 q11EdgeS001G032082F02LogP5 q11EdgeS001G032082F02LogP4_exact hBridge19
theorem q11EdgeS001G032082F02LogP6_exact : (q11EdgeS001G032082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G032082F02LogP6 := by
  have hBridge1 : q11EdgeS001G032082F02LogP6 = N3.frac (10901218830940764882438289968152734465948920778801361957827598189718382820378661253228790104216917787139267995358243629176158027761) (153887285973708026807660973097003734943649683701946520129385098582961318489502678885756735601864385068899956970303226393753002500205887225841) := rfl
  have hBridge2 : q11EdgeS001G032082F02LogP5 = N3.frac (2315061582701027559134590917854070506523668987344373577582277711295031985416286538670430802149875449836385449) (664766231521196688374770379741793949788825335983194401759079066355373512204976789213784780815202263392463233045804201) := rfl
  have hBridge3 : q11EdgeS001G032082F02LogY = N3.frac (-68620875517) (481134938371) := rfl
  have hInt4 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68620875517 : Int) * (-68620875517 : Int) * (231490828921265968133641 : Int) = (4708824556719610017289 : Int) * 481134938371 * 481134938371 := rfl
  have hBridge8 : (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) = N3.frac (4708824556719610017289) (231490828921265968133641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F02LogY ^ 2) = (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) := pow_two q11EdgeS001G032082F02LogY
  have hBridge10 : (q11EdgeS001G032082F02LogY ^ 2) = N3.frac (4708824556719610017289) (231490828921265968133641) := hBridge9.trans hBridge8
  have hInt11 : (664766231521196688374770379741793949788825335983194401759079066355373512204976789213784780815202263392463233045804201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (153887285973708026807660973097003734943649683701946520129385098582961318489502678885756735601864385068899956970303226393753002500205887225841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2315061582701027559134590917854070506523668987344373577582277711295031985416286538670430802149875449836385449 : Int) * (4708824556719610017289 : Int) * (153887285973708026807660973097003734943649683701946520129385098582961318489502678885756735601864385068899956970303226393753002500205887225841 : Int) = (10901218830940764882438289968152734465948920778801361957827598189718382820378661253228790104216917787139267995358243629176158027761 : Int) * 664766231521196688374770379741793949788825335983194401759079066355373512204976789213784780815202263392463233045804201 * 231490828921265968133641 := rfl
  have hBridge15 : (q11EdgeS001G032082F02LogP5 * (q11EdgeS001G032082F02LogY ^ 2)) = N3.frac (10901218830940764882438289968152734465948920778801361957827598189718382820378661253228790104216917787139267995358243629176158027761) (153887285973708026807660973097003734943649683701946520129385098582961318489502678885756735601864385068899956970303226393753002500205887225841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (153887285973708026807660973097003734943649683701946520129385098582961318489502678885756735601864385068899956970303226393753002500205887225841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (153887285973708026807660973097003734943649683701946520129385098582961318489502678885756735601864385068899956970303226393753002500205887225841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10901218830940764882438289968152734465948920778801361957827598189718382820378661253228790104216917787139267995358243629176158027761 : Int) * 153887285973708026807660973097003734943649683701946520129385098582961318489502678885756735601864385068899956970303226393753002500205887225841 = (10901218830940764882438289968152734465948920778801361957827598189718382820378661253228790104216917787139267995358243629176158027761 : Int) * 153887285973708026807660973097003734943649683701946520129385098582961318489502678885756735601864385068899956970303226393753002500205887225841 := rfl
  have hBridge19 : (q11EdgeS001G032082F02LogP5 * (q11EdgeS001G032082F02LogY ^ 2)) = q11EdgeS001G032082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F02LogY ^ 2) 5 q11EdgeS001G032082F02LogP5 q11EdgeS001G032082F02LogP6 q11EdgeS001G032082F02LogP5_exact hBridge19
def q11EdgeS001G032082F02LogPositive : QI := ⟨((3494832887595 : Rat) / 1099511627776), ((3494832887643 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G032082F02LogPositive_exact : logPos q11EdgeS001G032082F02LogArgument q11EdgeS001G032082F02LogK = q11EdgeS001G032082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G032082F02LogArgument q11EdgeS001G032082F02LogK q11EdgeS001G032082F02LogDown q11EdgeS001G032082F02LogUp q11EdgeS001G032082F02LogY q11EdgeS001G032082F02LogH0 q11EdgeS001G032082F02LogP6 q11EdgeS001G032082F02LogPositive
    q11EdgeS001G032082F02LogDown_exact q11EdgeS001G032082F02LogUp_exact q11EdgeS001G032082F02LogY_exact q11EdgeS001G032082F02LogH0_exact q11EdgeS001G032082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F02LogDown = N3.frac (206257031427) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G032082F02LogUp = N3.frac (825028125709) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G032082F02LogY = N3.frac (-68620875517) (481134938371) := rfl
  have hBridge7 : q11EdgeS001G032082F02LogH0 = N3.frac (2319226574762936139001500637422923682278960301144693011674910931934769805742642157343687802712342069034404221493253814348) (2303414992220946525218579365805316036018279789181768602095208964921369219790244574625764265524675842654885102503711556465) := rfl
  have hBridge8 : q11EdgeS001G032082F02LogP6 = N3.frac (10901218830940764882438289968152734465948920778801361957827598189718382820378661253228790104216917787139267995358243629176158027761) (153887285973708026807660973097003734943649683701946520129385098582961318489502678885756735601864385068899956970303226393753002500205887225841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (206257031427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206257031426 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G032082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (481134938371 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481134938370 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-68620875517 : Int) * 1 < (0 : Int) * 481134938371 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68620875516 rfl
  have hBridge16 : q11EdgeS001G032082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G032082F02LogY) = N3.frac (68620875517) (481134938371) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-68620875517) (481134938371))
  have hInt18 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2303414992220946525218579365805316036018279789181768602095208964921369219790244574625764265524675842654885102503711556465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1108253430325062550826327780470912995773833062597405108885861186811809680424715676959584200281988991535510636815209277518548261618515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-68620875517 : Int) * (2319226574762936139001500637422923682278960301144693011674910931934769805742642157343687802712342069034404221493253814348 : Int) * (1108253430325062550826327780470912995773833062597405108885861186811809680424715676959584200281988991535510636815209277518548261618515 : Int) = (-159147358082525734579842583916794597683855793693034811759323890732358298803916119217757528095634880078732072473347865849659536517916 : Int) * 481134938371 * 2303414992220946525218579365805316036018279789181768602095208964921369219790244574625764265524675842654885102503711556465 := rfl
  have hBridge22 : (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogH0) = N3.frac (-159147358082525734579842583916794597683855793693034811759323890732358298803916119217757528095634880078732072473347865849659536517916) (1108253430325062550826327780470912995773833062597405108885861186811809680424715676959584200281988991535510636815209277518548261618515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1108253430325062550826327780470912995773833062597405108885861186811809680424715676959584200281988991535510636815209277518548261618515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1108253430325062550826327780470912995773833062597405108885861186811809680424715676959584200281988991535510636815209277518548261618515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-159147358082525734579842583916794597683855793693034811759323890732358298803916119217757528095634880078732072473347865849659536517916 : Int) * (1108253430325062550826327780470912995773833062597405108885861186811809680424715676959584200281988991535510636815209277518548261618515 : Int) = (-318294716165051469159685167833589195367711587386069623518647781464716597607832238435515056191269760157464144946695731699319073035832 : Int) * 1 * 1108253430325062550826327780470912995773833062597405108885861186811809680424715676959584200281988991535510636815209277518548261618515 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogH0)) = N3.frac (-318294716165051469159685167833589195367711587386069623518647781464716597607832238435515056191269760157464144946695731699319073035832) (1108253430325062550826327780470912995773833062597405108885861186811809680424715676959584200281988991535510636815209277518548261618515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (153887285973708026807660973097003734943649683701946520129385098582961318489502678885756735601864385068899956970303226393753002500205887225841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74040549853040464204451978161688781016869709725749682095189610352838853402123774216137969933501162502824993385671394708140811437332768465216385693645011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68620875517 : Int) * (10901218830940764882438289968152734465948920778801361957827598189718382820378661253228790104216917787139267995358243629176158027761 : Int) * (74040549853040464204451978161688781016869709725749682095189610352838853402123774216137969933501162502824993385671394708140811437332768465216385693645011 : Int) = (748051180381562494998563035338958686231036368042622951378147019123759696803755484660924020061990572236706812651980169897455449287307811227437 : Int) * 481134938371 * 153887285973708026807660973097003734943649683701946520129385098582961318489502678885756735601864385068899956970303226393753002500205887225841 := rfl
  have hBridge32 : ((-q11EdgeS001G032082F02LogY) * q11EdgeS001G032082F02LogP6) = N3.frac (748051180381562494998563035338958686231036368042622951378147019123759696803755484660924020061990572236706812651980169897455449287307811227437) (74040549853040464204451978161688781016869709725749682095189610352838853402123774216137969933501162502824993385671394708140811437332768465216385693645011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (481134938371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-68620875517 : Int) * (-68620875517 : Int) * (231490828921265968133641 : Int) = (4708824556719610017289 : Int) * 481134938371 * 481134938371 := rfl
  have hBridge37 : (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) = N3.frac (4708824556719610017289) (231490828921265968133641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G032082F02LogY ^ 2) = (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogY) := pow_two q11EdgeS001G032082F02LogY
  have hBridge39 : (q11EdgeS001G032082F02LogY ^ 2) = N3.frac (4708824556719610017289) (231490828921265968133641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 231490828921265968133641 - (4708824556719610017289 : Int) * 1) * (231490828921265968133641 : Int) = (226782004364546358116352 : Int) * 1 * 231490828921265968133641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G032082F02LogY ^ 2)) = N3.frac (226782004364546358116352) (231490828921265968133641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (74040549853040464204451978161688781016869709725749682095189610352838853402123774216137969933501162502824993385671394708140811437332768465216385693645011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (231490828921265968133641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (72534468765657087618095896729343455610352998601693760273339360578720918547823135222803118356301379641877443033720793968090481005046000370031444719828992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (226782004364546358116352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (748051180381562494998563035338958686231036368042622951378147019123759696803755484660924020061990572236706812651980169897455449287307811227437 : Int) * 231490828921265968133641 * (72534468765657087618095896729343455610352998601693760273339360578720918547823135222803118356301379641877443033720793968090481005046000370031444719828992 : Int) = (748051180381562494998563035338958686231036368042622951378147019123759696803755484660924020061990572236706812651980169897455449287307811227437 : Int) * 74040549853040464204451978161688781016869709725749682095189610352838853402123774216137969933501162502824993385671394708140811437332768465216385693645011 * (226782004364546358116352 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G032082F02LogY) * q11EdgeS001G032082F02LogP6) / ((1 : Rat) - (q11EdgeS001G032082F02LogY ^ 2))) = N3.frac (748051180381562494998563035338958686231036368042622951378147019123759696803755484660924020061990572236706812651980169897455449287307811227437) (72534468765657087618095896729343455610352998601693760273339360578720918547823135222803118356301379641877443033720793968090481005046000370031444719828992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (72534468765657087618095896729343455610352998601693760273339360578720918547823135222803118356301379641877443033720793968090481005046000370031444719828992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (36267234382828543809047948364671727805176499300846880136669680289360459273911567611401559178150689820938721516860396984045240502523000185015722359914496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (748051180381562494998563035338958686231036368042622951378147019123759696803755484660924020061990572236706812651980169897455449287307811227437 : Int) * (36267234382828543809047948364671727805176499300846880136669680289360459273911567611401559178150689820938721516860396984045240502523000185015722359914496 : Int) = (748051180381562494998563035338958686231036368042622951378147019123759696803755484660924020061990572236706812651980169897455449287307811227437 : Int) * 1 * 72534468765657087618095896729343455610352998601693760273339360578720918547823135222803118356301379641877443033720793968090481005046000370031444719828992 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G032082F02LogY) * q11EdgeS001G032082F02LogP6) / ((1 : Rat) - (q11EdgeS001G032082F02LogY ^ 2)))) = N3.frac (748051180381562494998563035338958686231036368042622951378147019123759696803755484660924020061990572236706812651980169897455449287307811227437) (36267234382828543809047948364671727805176499300846880136669680289360459273911567611401559178150689820938721516860396984045240502523000185015722359914496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G032082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G032082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G032082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G032082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((825028125709 : Int) * 274877906944 - (206257031427 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G032082F02LogUp - q11EdgeS001G032082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (825028125708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (206257031427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (825028125708 : Int) = (1 : Int) * 1099511627776 * (206257031427 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G032082F02LogUp - q11EdgeS001G032082F02LogDown) / q11EdgeS001G032082F02LogDown) = N3.frac (1) (825028125708) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1108253430325062550826327780470912995773833062597405108885861186811809680424715676959584200281988991535510636815209277518548261618515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (36267234382828543809047948364671727805176499300846880136669680289360459273911567611401559178150689820938721516860396984045240502523000185015722359914496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (41888655712166968099450380361195845614978856692478146557853480734211330461367860591168800850764046743184223351973758516572252780414065213693159325701242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-318294716165051469159685167833589195367711587386069623518647781464716597607832238435515056191269760157464144946695731699319073035832 : Int) * 36267234382828543809047948364671727805176499300846880136669680289360459273911567611401559178150689820938721516860396984045240502523000185015722359914496 - (748051180381562494998563035338958686231036368042622951378147019123759696803755484660924020061990572236706812651980169897455449287307811227437 : Int) * 1108253430325062550826327780470912995773833062597405108885861186811809680424715676959584200281988991535510636815209277518548261618515) * (41888655712166968099450380361195845614978856692478146557853480734211330461367860591168800850764046743184223351973758516572252780414065213693159325701242880 : Int) = (-12030585619289790200811548873444392495526252377373095495172375351245201798912917276021902514241682527880076548943698185739904785641261993452795836254543879 : Int) * 1108253430325062550826327780470912995773833062597405108885861186811809680424715676959584200281988991535510636815209277518548261618515 * 36267234382828543809047948364671727805176499300846880136669680289360459273911567611401559178150689820938721516860396984045240502523000185015722359914496 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082F02LogY) * q11EdgeS001G032082F02LogP6) / ((1 : Rat) - (q11EdgeS001G032082F02LogY ^ 2))))) = N3.frac (-12030585619289790200811548873444392495526252377373095495172375351245201798912917276021902514241682527880076548943698185739904785641261993452795836254543879) (41888655712166968099450380361195845614978856692478146557853480734211330461367860591168800850764046743184223351973758516572252780414065213693159325701242880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G032082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (41888655712166968099450380361195845614978856692478146557853480734211330461367860591168800850764046743184223351973758516572252780414065213693159325701242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (798962702029551851262099845146099960612847455834925585896558394130922898509366237471939103141098914016422717132067842799611144645959190629828630937600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12030585619289790200811548873444392495526252377373095495172375351245201798912917276021902514241682527880076548943698185739904785641261993452795836254543879 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 41888655712166968099450380361195845614978856692478146557853480734211330461367860591168800850764046743184223351973758516572252780414065213693159325701242880) * (798962702029551851262099845146099960612847455834925585896558394130922898509366237471939103141098914016422717132067842799611144645959190629828630937600000000000000000000 : Int) = (2539528511092836749165839993154040811121068744044783969855399031133824695075136168370749547445459181776832611235938987090000384720745577038063422022804410256685249800021 : Int) * 41888655712166968099450380361195845614978856692478146557853480734211330461367860591168800850764046743184223351973758516572252780414065213693159325701242880 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082F02LogY) * q11EdgeS001G032082F02LogP6) / ((1 : Rat) - (q11EdgeS001G032082F02LogY ^ 2))))) + ((q11EdgeS001G032082F02LogK : Rat) * L2.lo)) = N3.frac (2539528511092836749165839993154040811121068744044783969855399031133824695075136168370749547445459181776832611235938987090000384720745577038063422022804410256685249800021) (798962702029551851262099845146099960612847455834925585896558394130922898509366237471939103141098914016422717132067842799611144645959190629828630937600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1108253430325062550826327780470912995773833062597405108885861186811809680424715676959584200281988991535510636815209277518548261618515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (36267234382828543809047948364671727805176499300846880136669680289360459273911567611401559178150689820938721516860396984045240502523000185015722359914496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (41888655712166968099450380361195845614978856692478146557853480734211330461367860591168800850764046743184223351973758516572252780414065213693159325701242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-318294716165051469159685167833589195367711587386069623518647781464716597607832238435515056191269760157464144946695731699319073035832 : Int) * 36267234382828543809047948364671727805176499300846880136669680289360459273911567611401559178150689820938721516860396984045240502523000185015722359914496 + (748051180381562494998563035338958686231036368042622951378147019123759696803755484660924020061990572236706812651980169897455449287307811227437 : Int) * 1108253430325062550826327780470912995773833062597405108885861186811809680424715676959584200281988991535510636815209277518548261618515) * (41888655712166968099450380361195845614978856692478146557853480734211330461367860591168800850764046743184223351973758516572252780414065213693159325701242880 : Int) = (-12030585617561791974130139509997711883893257812179401484993916333561682184737032376405227344674948041536878327076905448513830593178139905599114792319164409 : Int) * 1108253430325062550826327780470912995773833062597405108885861186811809680424715676959584200281988991535510636815209277518548261618515 * 36267234382828543809047948364671727805176499300846880136669680289360459273911567611401559178150689820938721516860396984045240502523000185015722359914496 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082F02LogY) * q11EdgeS001G032082F02LogP6) / ((1 : Rat) - (q11EdgeS001G032082F02LogY ^ 2))))) = N3.frac (-12030585617561791974130139509997711883893257812179401484993916333561682184737032376405227344674948041536878327076905448513830593178139905599114792319164409) (41888655712166968099450380361195845614978856692478146557853480734211330461367860591168800850764046743184223351973758516572252780414065213693159325701242880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (41888655712166968099450380361195845614978856692478146557853480734211330461367860591168800850764046743184223351973758516572252780414065213693159325701242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (825028125708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (41888655712166968099450380361195845614978856692478146557853480734211330461367860591168800850764046743184223351973758516572252780414065213693159325701242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-12030585617561791974130139509997711883893257812179401484993916333561682184737032376405227344674948041536878327076905448513830593178139905599114792319164409 : Int) * 825028125708 + (1 : Int) * 41888655712166968099450380361195845614978856692478146557853480734211330461367860591168800850764046743184223351973758516572252780414065213693159325701242880) * (41888655712166968099450380361195845614978856692478146557853480734211330461367860591168800850764046743184223351973758516572252780414065213693159325701242880 : Int) = (-12030585617511019576914929288078208784235670198354228160018776325485649194932739372842556782300122283094537455647817032430828380459868408883923603486253049 : Int) * 41888655712166968099450380361195845614978856692478146557853480734211330461367860591168800850764046743184223351973758516572252780414065213693159325701242880 * 825028125708 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082F02LogY) * q11EdgeS001G032082F02LogP6) / ((1 : Rat) - (q11EdgeS001G032082F02LogY ^ 2))))) + ((q11EdgeS001G032082F02LogUp - q11EdgeS001G032082F02LogDown) / q11EdgeS001G032082F02LogDown)) = N3.frac (-12030585617511019576914929288078208784235670198354228160018776325485649194932739372842556782300122283094537455647817032430828380459868408883923603486253049) (41888655712166968099450380361195845614978856692478146557853480734211330461367860591168800850764046743184223351973758516572252780414065213693159325701242880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G032082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (41888655712166968099450380361195845614978856692478146557853480734211330461367860591168800850764046743184223351973758516572252780414065213693159325701242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (798962702029551851262099845146099960612847455834925585896558394130922898509366237471939103141098914016422717132067842799611144645959190629828630937600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12030585617511019576914929288078208784235670198354228160018776325485649194932739372842556782300122283094537455647817032430828380459868408883923603486253049 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 41888655712166968099450380361195845614978856692478146557853480734211330461367860591168800850764046743184223351973758516572252780414065213693159325701242880) * (798962702029551851262099845146099960612847455834925585896558394130922898509366237471939103141098914016422717132067842799611144645959190629828630937600000000000000000000 : Int) = (2539528511126764106345597356739074581716387234661102607001938591627712469290251626036200642726075933404590314970331179683098024223104249697970448250190143976863201548459 : Int) * 41888655712166968099450380361195845614978856692478146557853480734211330461367860591168800850764046743184223351973758516572252780414065213693159325701242880 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082F02LogY) * q11EdgeS001G032082F02LogP6) / ((1 : Rat) - (q11EdgeS001G032082F02LogY ^ 2))))) + ((q11EdgeS001G032082F02LogUp - q11EdgeS001G032082F02LogDown) / q11EdgeS001G032082F02LogDown)) + ((q11EdgeS001G032082F02LogK : Rat) * L2.hi)) = N3.frac (2539528511126764106345597356739074581716387234661102607001938591627712469290251626036200642726075933404590314970331179683098024223104249697970448250190143976863201548459) (798962702029551851262099845146099960612847455834925585896558394130922898509366237471939103141098914016422717132067842799611144645959190629828630937600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (798962702029551851262099845146099960612847455834925585896558394130922898509366237471939103141098914016422717132067842799611144645959190629828630937600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3494832887595 : Int) * 798962702029551851262099845146099960612847455834925585896558394130922898509366237471939103141098914016422717132067842799611144645959190629828630937600000000000000000000 ≤ (2539528511092836749165839993154040811121068744044783969855399031133824695075136168370749547445459181776832611235938987090000384720745577038063422022804410256685249800021 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 604343358662594052013238546548218242654111927164724530855519494894290252717012162370915141677076578687326862339426830592426468100460859360363454727708993710268188983296 rfl
  have hInt115 : (2539528511092836749165839993154040811121068744044783969855399031133824695075136168370749547445459181776832611235938987090000384720745577038063422022804410256685249800021 : Int) * 1099511627776 < ((3494832887595 : Int)+1) * 798962702029551851262099845146099960612847455834925585896558394130922898509366237471939103141098914016422717132067842799611144645959190629828630937600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194619343366957799248861298597881717958735528670201055041038899236632645792354075101023961464022335329095854792641012207184676545498331269465176209891006289731811016703 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082F02LogY) * q11EdgeS001G032082F02LogP6) / ((1 : Rat) - (q11EdgeS001G032082F02LogY ^ 2))))) + ((q11EdgeS001G032082F02LogK : Rat) * L2.lo))) = N3.frac (3494832887595) 1099511627776 := root129_rdn_cert (3494832887595 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (798962702029551851262099845146099960612847455834925585896558394130922898509366237471939103141098914016422717132067842799611144645959190629828630937600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3494832887643 : Int)-1) * 798962702029551851262099845146099960612847455834925585896558394130922898509366237471939103141098914016422717132067842799611144645959190629828630937600000000000000000000 < (2539528511126764106345597356739074581716387234661102607001938591627712469290251626036200642726075933404590314970331179683098024223104249697970448250190143976863201548459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356620082126436514797293923871118276550167700600833997931444096668071664296149610502773377494798077840972789154714250352325437425500959850830192373460817020918834397183 rfl
  have hInt119 : (2539528511126764106345597356739074581716387234661102607001938591627712469290251626036200642726075933404590314970331179683098024223104249697970448250190143976863201548459 : Int) * 1099511627776 ≤ (3494832887643 : Int) * 798962702029551851262099845146099960612847455834925585896558394130922898509366237471939103141098914016422717132067842799611144645959190629828630937600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 442342619903115336464805921274981684062679755234091587965114297462851234213216626969165725646300836175449927977353592447285707220458230778998438564139182979081165602816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082F02LogY) * q11EdgeS001G032082F02LogP6) / ((1 : Rat) - (q11EdgeS001G032082F02LogY ^ 2))))) + ((q11EdgeS001G032082F02LogUp - q11EdgeS001G032082F02LogDown) / q11EdgeS001G032082F02LogDown)) + ((q11EdgeS001G032082F02LogK : Rat) * L2.hi))) = N3.frac (3494832887643) 1099511627776 := root129_rup_cert (3494832887643 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G032082F02LogPositive.lo = N3.frac (3494832887595) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G032082F02LogPositive.hi = N3.frac (3494832887643) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3494832887595 : Int) * 1099511627776 = (3494832887595 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082F02LogY) * q11EdgeS001G032082F02LogP6) / ((1 : Rat) - (q11EdgeS001G032082F02LogY ^ 2))))) + ((q11EdgeS001G032082F02LogK : Rat) * L2.lo))) = q11EdgeS001G032082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3494832887643 : Int) * 1099511627776 = (3494832887643 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G032082F02LogY * q11EdgeS001G032082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082F02LogY) * q11EdgeS001G032082F02LogP6) / ((1 : Rat) - (q11EdgeS001G032082F02LogY ^ 2))))) + ((q11EdgeS001G032082F02LogUp - q11EdgeS001G032082F02LogDown) / q11EdgeS001G032082F02LogDown)) + ((q11EdgeS001G032082F02LogK : Rat) * L2.hi))) = q11EdgeS001G032082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G032082F02LogValue : QI := ⟨((3494832887595 : Rat) / 1099511627776), ((3494832887643 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G032082F02LogValue_exact : logI q11EdgeS001G032082F02LogArgument = q11EdgeS001G032082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G032082F02LogArgument q11EdgeS001G032082F02LogK q11EdgeS001G032082F02LogPositive q11EdgeS001G032082F02LogValue q11EdgeS001G032082F02LogK_exact q11EdgeS001G032082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F02LogArgument = N3.frac (604012711162004969793709794046696997680252841) (25155165114707730163477834798061346025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25155165114707730163477834798061346025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25155165114707730163477834798061346024999999 rfl
  have hInt7 : (0 : Int) * 25155165114707730163477834798061346025000000 < (604012711162004969793709794046696997680252841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 604012711162004969793709794046696997680252840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G032082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082F02LogPositive.lo = N3.frac (3494832887595) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G032082F02LogPositive.hi = N3.frac (3494832887643) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G032082F02LogValue.lo = N3.frac (3494832887595) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G032082F02LogValue.hi = N3.frac (3494832887643) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3494832887595 : Int) * 1099511627776 = (3494832887595 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G032082F02LogPositive.lo = q11EdgeS001G032082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3494832887643 : Int) * 1099511627776 = (3494832887643 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G032082F02LogPositive.hi = q11EdgeS001G032082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G032082F02AtanMagnitude : Rat := ((24568404299258138694029 : Rat) / 637354964050000000000)
def q11EdgeS001G032082F02AtanReduced : Rat := ((637354964050000000000 : Rat) / 24568404299258138694029)
def q11EdgeS001G032082F02AtanRatio : Rat := ((637354964050000000000 : Rat) / 24568404299258138694029)
def q11EdgeS001G032082F02AtanDown : Rat := ((3565449273 : Rat) / 137438953472)
def q11EdgeS001G032082F02AtanUp : Rat := ((28523594185 : Rat) / 1099511627776)
def q11EdgeS001G032082F02AtanIndex : Nat := 0
theorem q11EdgeS001G032082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G032082F02AtanArgument = q11EdgeS001G032082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G032082F02AtanArgument = N3.frac (24568404299258138694029) (637354964050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt5 : (0 : Int) * 637354964050000000000 ≤ (24568404299258138694029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24568404299258138694029 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G032082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G032082F02AtanMagnitude = N3.frac (24568404299258138694029) (637354964050000000000) := rfl
  have hInt8 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24568404299258138694029 : Int) * 637354964050000000000 = (24568404299258138694029 : Int) * 637354964050000000000 := rfl
  have hBridge11 : q11EdgeS001G032082F02AtanArgument = q11EdgeS001G032082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G032082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G032082F02AtanMagnitude = q11EdgeS001G032082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G032082F02AtanMagnitude = N3.frac (24568404299258138694029) (637354964050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt5 : (1 : Int) * 637354964050000000000 < (24568404299258138694029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23931049335208138694028 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G032082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24568404299258138694029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24568404299258138694029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 637354964050000000000 * (24568404299258138694029 : Int) = (637354964050000000000 : Int) * 1 * (24568404299258138694029 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G032082F02AtanMagnitude) = N3.frac (637354964050000000000) (24568404299258138694029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G032082F02AtanReduced = N3.frac (637354964050000000000) (24568404299258138694029) := rfl
  have hInt14 : (24568404299258138694029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24568404299258138694029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (637354964050000000000 : Int) * 24568404299258138694029 = (637354964050000000000 : Int) * 24568404299258138694029 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G032082F02AtanMagnitude) = q11EdgeS001G032082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G032082F02AtanIndex_exact : atIdx q11EdgeS001G032082F02AtanReduced = q11EdgeS001G032082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G032082F02AtanReduced = N3.frac (637354964050000000000) (24568404299258138694029) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24568404299258138694029 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24568404299258138694028 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (637354964050000000000 : Int) * 8 < (1 : Int) * 24568404299258138694029 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19469564586858138694028 rfl
  have hBridge13 : q11EdgeS001G032082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G032082F02AtanIndex]
theorem q11EdgeS001G032082F02AtanRatio_exact : (q11EdgeS001G032082F02AtanReduced - (q11EdgeS001G032082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G032082F02AtanReduced * ((q11EdgeS001G032082F02AtanIndex : Rat) / 4)) = q11EdgeS001G032082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G032082F02AtanReduced = N3.frac (637354964050000000000) (24568404299258138694029) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G032082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G032082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G032082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G032082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24568404299258138694029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24568404299258138694029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((637354964050000000000 : Int) * 1 - (0 : Int) * 24568404299258138694029) * (24568404299258138694029 : Int) = (637354964050000000000 : Int) * 24568404299258138694029 * 1 := rfl
  have hBridge16 : (q11EdgeS001G032082F02AtanReduced - ((q11EdgeS001G032082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (637354964050000000000) (24568404299258138694029) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24568404299258138694029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (637354964050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24568404299258138694029 * 1 := rfl
  have hBridge22 : (q11EdgeS001G032082F02AtanReduced * ((q11EdgeS001G032082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G032082F02AtanReduced * ((q11EdgeS001G032082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24568404299258138694029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24568404299258138694029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (637354964050000000000 : Int) * 1 * (24568404299258138694029 : Int) = (637354964050000000000 : Int) * 24568404299258138694029 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082F02AtanReduced - ((q11EdgeS001G032082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082F02AtanReduced * ((q11EdgeS001G032082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (637354964050000000000) (24568404299258138694029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G032082F02AtanRatio = N3.frac (637354964050000000000) (24568404299258138694029) := rfl
  have hInt35 : (24568404299258138694029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24568404299258138694029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (637354964050000000000 : Int) * 24568404299258138694029 = (637354964050000000000 : Int) * 24568404299258138694029 := rfl
  have hBridge38 : ((q11EdgeS001G032082F02AtanReduced - ((q11EdgeS001G032082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082F02AtanReduced * ((q11EdgeS001G032082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G032082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G032082F02AtanDown_exact : rdn q11EdgeS001G032082F02AtanRatio = q11EdgeS001G032082F02AtanDown := by
  have hBridge1 : q11EdgeS001G032082F02AtanRatio = N3.frac (637354964050000000000) (24568404299258138694029) := rfl
  have hInt2 : 0 < (24568404299258138694029 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (28523594184 : Int) * 24568404299258138694029 ≤ (637354964050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13249421085129060072664 rfl
  have hInt4 : (637354964050000000000 : Int) * 1099511627776 < ((28523594184 : Int)+1) * 24568404299258138694029 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11318983214129078621364 rfl
  have hBridge5 : (rdn q11EdgeS001G032082F02AtanRatio) = N3.frac (28523594184) 1099511627776 := root129_rdn_cert (28523594184 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082F02AtanDown = N3.frac (3565449273) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28523594184 : Int) * 137438953472 = (3565449273 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G032082F02AtanRatio) = q11EdgeS001G032082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G032082F02AtanUp_exact : rup q11EdgeS001G032082F02AtanRatio = q11EdgeS001G032082F02AtanUp := by
  have hBridge1 : q11EdgeS001G032082F02AtanRatio = N3.frac (637354964050000000000) (24568404299258138694029) := rfl
  have hInt2 : 0 < (24568404299258138694029 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((28523594185 : Int)-1) * 24568404299258138694029 < (637354964050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13249421085129060072663 rfl
  have hInt4 : (637354964050000000000 : Int) * 1099511627776 ≤ (28523594185 : Int) * 24568404299258138694029 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11318983214129078621365 rfl
  have hBridge5 : (rup q11EdgeS001G032082F02AtanRatio) = N3.frac (28523594185) 1099511627776 := root129_rup_cert (28523594185 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082F02AtanUp = N3.frac (28523594185) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28523594185 : Int) * 1099511627776 = (28523594185 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G032082F02AtanRatio) = q11EdgeS001G032082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G032082F02AtanH0 : Rat := ((925681806775371730479834572700036328162631178592861246385615974514463030487427391717763415509175948268247646217613 : Rat) / (385 * 2 ^ 370))
def q11EdgeS001G032082F02AtanH1 : Rat := ((48996395240644598293166882394091202570870352321464559464946801695804401224015447462951573289 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS001G032082F02AtanH2 : Rat := ((518729626822510026862050455522063092315854638769499272989972522089133 : Rat) / (385 * 2 ^ 222))
def q11EdgeS001G032082F02AtanH3 : Rat := ((3922877832196031831008719304311166397247766695 : Rat) / (77 * 2 ^ 148))
def q11EdgeS001G032082F02AtanH4 : Rat := ((207669713389599363345863 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G032082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082F02AtanP1 : Rat := ((12712428518336228529 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G032082F02AtanP2 : Rat := ((161605838833808238605362629667713503841 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G032082F02AtanP3 : Rat := ((2054402674320552208459062860653676098566778007827895279889 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G032082F02AtanP4 : Rat := ((26116447145178802957483336888846344219311405167150129969820039189625121753281 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G032082F02AtanP5 : Rat := ((332003467485991795532143631735947134277766996193418596168020632843979413677081551216109571553649 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G032082F02AtanP6 : Rat := ((4220570348255436904532562039269985621048355717148391080372732746649029957256231039458276509409799796908485647852321 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G032082F02AtanH6_exact : hsum (-q11EdgeS001G032082F02AtanDown ^ 2) 6 0 = q11EdgeS001G032082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G032082F02AtanDown = N3.frac (3565449273) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3565449273 : Int) * (3565449273 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12712428518336228529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanDown) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F02AtanDown ^ 2) = (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanDown) := pow_two q11EdgeS001G032082F02AtanDown
  have hBridge8 : (q11EdgeS001G032082F02AtanDown ^ 2) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F02AtanDown ^ 2)) = N3.frac (-12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G032082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G032082F02AtanH5_exact : hsum (-q11EdgeS001G032082F02AtanDown ^ 2) 5 1 = q11EdgeS001G032082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G032082F02AtanDown = N3.frac (3565449273) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3565449273 : Int) * (3565449273 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12712428518336228529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanDown) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F02AtanDown ^ 2) = (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanDown) := pow_two q11EdgeS001G032082F02AtanDown
  have hBridge8 : (q11EdgeS001G032082F02AtanDown ^ 2) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F02AtanDown ^ 2)) = N3.frac (-12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12712428518336228529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F02AtanDown ^ 2)) * q11EdgeS001G032082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082F02AtanDown ^ 2)) * q11EdgeS001G032082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082F02AtanDown ^ 2)) * q11EdgeS001G032082F02AtanH6)) = q11EdgeS001G032082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F02AtanDown ^ 2) 5 0 q11EdgeS001G032082F02AtanH6 q11EdgeS001G032082F02AtanH5 q11EdgeS001G032082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_907d12e3e0ee26b4 : q11EdgeS001G032082F02AtanH4 = N3.frac (207669713389599363345863) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G032082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F02AtanH4_exact : hsum (-q11EdgeS001G032082F02AtanDown ^ 2) 4 2 = q11EdgeS001G032082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G032082F02AtanDown = N3.frac (3565449273) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3565449273 : Int) * (3565449273 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12712428518336228529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanDown) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F02AtanDown ^ 2) = (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanDown) := pow_two q11EdgeS001G032082F02AtanDown
  have hBridge8 : (q11EdgeS001G032082F02AtanDown ^ 2) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F02AtanDown ^ 2)) = N3.frac (-12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F02AtanH4 = N3.frac (207669713389599363345863) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_907d12e3e0ee26b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12712428518336228529 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-12712428518336228529 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F02AtanDown ^ 2)) * q11EdgeS001G032082F02AtanH5) = N3.frac (-12712428518336228529) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-12712428518336228529 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207669713389599363345863 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082F02AtanDown ^ 2)) * q11EdgeS001G032082F02AtanH5)) = N3.frac (207669713389599363345863) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207669713389599363345863 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207669713389599363345863 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082F02AtanDown ^ 2)) * q11EdgeS001G032082F02AtanH5)) = q11EdgeS001G032082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F02AtanDown ^ 2) 4 1 q11EdgeS001G032082F02AtanH5 q11EdgeS001G032082F02AtanH4 q11EdgeS001G032082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1211fe4bd8a886a5 : q11EdgeS001G032082F02AtanH3 = N3.frac (3922877832196031831008719304311166397247766695) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G032082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F02AtanH3_exact : hsum (-q11EdgeS001G032082F02AtanDown ^ 2) 3 3 = q11EdgeS001G032082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G032082F02AtanDown = N3.frac (3565449273) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3565449273 : Int) * (3565449273 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12712428518336228529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanDown) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F02AtanDown ^ 2) = (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanDown) := pow_two q11EdgeS001G032082F02AtanDown
  have hBridge8 : (q11EdgeS001G032082F02AtanDown ^ 2) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F02AtanDown ^ 2)) = N3.frac (-12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F02AtanH3 = N3.frac (3922877832196031831008719304311166397247766695) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1211fe4bd8a886a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F02AtanH4 = N3.frac (207669713389599363345863) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_907d12e3e0ee26b4
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12712428518336228529 : Int) * (207669713389599363345863 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-293331820765405985938158810706461114969503 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F02AtanDown ^ 2)) * q11EdgeS001G032082F02AtanH4) = N3.frac (-293331820765405985938158810706461114969503) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-293331820765405985938158810706461114969503 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3922877832196031831008719304311166397247766695 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082F02AtanDown ^ 2)) * q11EdgeS001G032082F02AtanH4)) = N3.frac (3922877832196031831008719304311166397247766695) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3922877832196031831008719304311166397247766695 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3922877832196031831008719304311166397247766695 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082F02AtanDown ^ 2)) * q11EdgeS001G032082F02AtanH4)) = q11EdgeS001G032082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F02AtanDown ^ 2) 3 2 q11EdgeS001G032082F02AtanH4 q11EdgeS001G032082F02AtanH3 q11EdgeS001G032082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_08fd8c993fbdc346 : q11EdgeS001G032082F02AtanH2 = N3.frac (518729626822510026862050455522063092315854638769499272989972522089133) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G032082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F02AtanH2_exact : hsum (-q11EdgeS001G032082F02AtanDown ^ 2) 2 4 = q11EdgeS001G032082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G032082F02AtanDown = N3.frac (3565449273) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3565449273 : Int) * (3565449273 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12712428518336228529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanDown) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F02AtanDown ^ 2) = (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanDown) := pow_two q11EdgeS001G032082F02AtanDown
  have hBridge8 : (q11EdgeS001G032082F02AtanDown ^ 2) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F02AtanDown ^ 2)) = N3.frac (-12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F02AtanH2 = N3.frac (518729626822510026862050455522063092315854638769499272989972522089133) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_08fd8c993fbdc346
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F02AtanH3 = N3.frac (3922877832196031831008719304311166397247766695) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1211fe4bd8a886a5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12712428518336228529 : Int) * (3922877832196031831008719304311166397247766695 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-49869304027957837057916980612959630332078272881349454254395041655 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F02AtanDown ^ 2)) * q11EdgeS001G032082F02AtanH3) = N3.frac (-49869304027957837057916980612959630332078272881349454254395041655) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-49869304027957837057916980612959630332078272881349454254395041655 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518729626822510026862050455522063092315854638769499272989972522089133 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082F02AtanDown ^ 2)) * q11EdgeS001G032082F02AtanH3)) = N3.frac (518729626822510026862050455522063092315854638769499272989972522089133) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518729626822510026862050455522063092315854638769499272989972522089133 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518729626822510026862050455522063092315854638769499272989972522089133 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082F02AtanDown ^ 2)) * q11EdgeS001G032082F02AtanH3)) = q11EdgeS001G032082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F02AtanDown ^ 2) 2 3 q11EdgeS001G032082F02AtanH3 q11EdgeS001G032082F02AtanH2 q11EdgeS001G032082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c7ed807b3b8794b0 : q11EdgeS001G032082F02AtanH1 = N3.frac (48996395240644598293166882394091202570870352321464559464946801695804401224015447462951573289) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G032082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F02AtanH1_exact : hsum (-q11EdgeS001G032082F02AtanDown ^ 2) 1 5 = q11EdgeS001G032082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G032082F02AtanDown = N3.frac (3565449273) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3565449273 : Int) * (3565449273 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12712428518336228529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanDown) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F02AtanDown ^ 2) = (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanDown) := pow_two q11EdgeS001G032082F02AtanDown
  have hBridge8 : (q11EdgeS001G032082F02AtanDown ^ 2) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F02AtanDown ^ 2)) = N3.frac (-12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F02AtanH1 = N3.frac (48996395240644598293166882394091202570870352321464559464946801695804401224015447462951573289) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c7ed807b3b8794b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F02AtanH2 = N3.frac (518729626822510026862050455522063092315854638769499272989972522089133) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_08fd8c993fbdc346
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12712428518336228529 : Int) * (518729626822510026862050455522063092315854638769499272989972522089133 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-6594313301324385889197327753153143143535300374010521995109288928466267179947343195475357 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F02AtanDown ^ 2)) * q11EdgeS001G032082F02AtanH2) = N3.frac (-6594313301324385889197327753153143143535300374010521995109288928466267179947343195475357) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-6594313301324385889197327753153143143535300374010521995109288928466267179947343195475357 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48996395240644598293166882394091202570870352321464559464946801695804401224015447462951573289 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082F02AtanDown ^ 2)) * q11EdgeS001G032082F02AtanH2)) = N3.frac (48996395240644598293166882394091202570870352321464559464946801695804401224015447462951573289) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48996395240644598293166882394091202570870352321464559464946801695804401224015447462951573289 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48996395240644598293166882394091202570870352321464559464946801695804401224015447462951573289 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082F02AtanDown ^ 2)) * q11EdgeS001G032082F02AtanH2)) = q11EdgeS001G032082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F02AtanDown ^ 2) 1 4 q11EdgeS001G032082F02AtanH2 q11EdgeS001G032082F02AtanH1 q11EdgeS001G032082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_be7f2a7581497d6d : q11EdgeS001G032082F02AtanH0 = N3.frac (925681806775371730479834572700036328162631178592861246385615974514463030487427391717763415509175948268247646217613) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G032082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F02AtanH0_exact : hsum (-q11EdgeS001G032082F02AtanDown ^ 2) 0 6 = q11EdgeS001G032082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G032082F02AtanDown = N3.frac (3565449273) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3565449273 : Int) * (3565449273 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12712428518336228529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanDown) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F02AtanDown ^ 2) = (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanDown) := pow_two q11EdgeS001G032082F02AtanDown
  have hBridge8 : (q11EdgeS001G032082F02AtanDown ^ 2) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F02AtanDown ^ 2)) = N3.frac (-12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F02AtanH0 = N3.frac (925681806775371730479834572700036328162631178592861246385615974514463030487427391717763415509175948268247646217613) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_be7f2a7581497d6d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F02AtanH1 = N3.frac (48996395240644598293166882394091202570870352321464559464946801695804401224015447462951573289) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c7ed807b3b8794b0
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12712428518336228529 : Int) * (48996395240644598293166882394091202570870352321464559464946801695804401224015447462951573289 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-207621057384281283314257778191901509957909488754779442026418102395055573755841033365277614035265215062398720627 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F02AtanDown ^ 2)) * q11EdgeS001G032082F02AtanH1) = N3.frac (-207621057384281283314257778191901509957909488754779442026418102395055573755841033365277614035265215062398720627) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-207621057384281283314257778191901509957909488754779442026418102395055573755841033365277614035265215062398720627 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925681806775371730479834572700036328162631178592861246385615974514463030487427391717763415509175948268247646217613 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082F02AtanDown ^ 2)) * q11EdgeS001G032082F02AtanH1)) = N3.frac (925681806775371730479834572700036328162631178592861246385615974514463030487427391717763415509175948268247646217613) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925681806775371730479834572700036328162631178592861246385615974514463030487427391717763415509175948268247646217613 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925681806775371730479834572700036328162631178592861246385615974514463030487427391717763415509175948268247646217613 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082F02AtanDown ^ 2)) * q11EdgeS001G032082F02AtanH1)) = q11EdgeS001G032082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F02AtanDown ^ 2) 0 5 q11EdgeS001G032082F02AtanH1 q11EdgeS001G032082F02AtanH0 q11EdgeS001G032082F02AtanH1_exact hBridge33
theorem q11EdgeS001G032082F02AtanP0_exact : (q11EdgeS001G032082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G032082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G032082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1355a079556226d4 : q11EdgeS001G032082F02AtanP1 = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G032082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F02AtanP1_exact : (q11EdgeS001G032082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G032082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G032082F02AtanP1 = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1355a079556226d4
  have hBridge2 : q11EdgeS001G032082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082F02AtanDown = N3.frac (3565449273) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3565449273 : Int) * (3565449273 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12712428518336228529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanDown) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F02AtanDown ^ 2) = (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanDown) := pow_two q11EdgeS001G032082F02AtanDown
  have hBridge10 : (q11EdgeS001G032082F02AtanDown ^ 2) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12712428518336228529 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12712428518336228529 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F02AtanP0 * (q11EdgeS001G032082F02AtanDown ^ 2)) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12712428518336228529 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (12712428518336228529 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F02AtanP0 * (q11EdgeS001G032082F02AtanDown ^ 2)) = q11EdgeS001G032082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F02AtanDown ^ 2) 0 q11EdgeS001G032082F02AtanP0 q11EdgeS001G032082F02AtanP1 q11EdgeS001G032082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_329b3518fc3a3530 : q11EdgeS001G032082F02AtanP2 = N3.frac (161605838833808238605362629667713503841) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G032082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F02AtanP2_exact : (q11EdgeS001G032082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G032082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G032082F02AtanP2 = N3.frac (161605838833808238605362629667713503841) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_329b3518fc3a3530
  have hBridge2 : q11EdgeS001G032082F02AtanP1 = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1355a079556226d4
  have hBridge3 : q11EdgeS001G032082F02AtanDown = N3.frac (3565449273) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3565449273 : Int) * (3565449273 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12712428518336228529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanDown) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F02AtanDown ^ 2) = (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanDown) := pow_two q11EdgeS001G032082F02AtanDown
  have hBridge10 : (q11EdgeS001G032082F02AtanDown ^ 2) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12712428518336228529 : Int) * (12712428518336228529 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (161605838833808238605362629667713503841 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F02AtanP1 * (q11EdgeS001G032082F02AtanDown ^ 2)) = N3.frac (161605838833808238605362629667713503841) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (161605838833808238605362629667713503841 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (161605838833808238605362629667713503841 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F02AtanP1 * (q11EdgeS001G032082F02AtanDown ^ 2)) = q11EdgeS001G032082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F02AtanDown ^ 2) 1 q11EdgeS001G032082F02AtanP1 q11EdgeS001G032082F02AtanP2 q11EdgeS001G032082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_98fb09d0e2fb284c : q11EdgeS001G032082F02AtanP3 = N3.frac (2054402674320552208459062860653676098566778007827895279889) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G032082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F02AtanP3_exact : (q11EdgeS001G032082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G032082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G032082F02AtanP3 = N3.frac (2054402674320552208459062860653676098566778007827895279889) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_98fb09d0e2fb284c
  have hBridge2 : q11EdgeS001G032082F02AtanP2 = N3.frac (161605838833808238605362629667713503841) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_329b3518fc3a3530
  have hBridge3 : q11EdgeS001G032082F02AtanDown = N3.frac (3565449273) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3565449273 : Int) * (3565449273 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12712428518336228529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanDown) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F02AtanDown ^ 2) = (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanDown) := pow_two q11EdgeS001G032082F02AtanDown
  have hBridge10 : (q11EdgeS001G032082F02AtanDown ^ 2) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (161605838833808238605362629667713503841 : Int) * (12712428518336228529 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (2054402674320552208459062860653676098566778007827895279889 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F02AtanP2 * (q11EdgeS001G032082F02AtanDown ^ 2)) = N3.frac (2054402674320552208459062860653676098566778007827895279889) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2054402674320552208459062860653676098566778007827895279889 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (2054402674320552208459062860653676098566778007827895279889 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F02AtanP2 * (q11EdgeS001G032082F02AtanDown ^ 2)) = q11EdgeS001G032082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F02AtanDown ^ 2) 2 q11EdgeS001G032082F02AtanP2 q11EdgeS001G032082F02AtanP3 q11EdgeS001G032082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5bef38f576cbffbd : q11EdgeS001G032082F02AtanP4 = N3.frac (26116447145178802957483336888846344219311405167150129969820039189625121753281) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G032082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F02AtanP4_exact : (q11EdgeS001G032082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G032082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G032082F02AtanP4 = N3.frac (26116447145178802957483336888846344219311405167150129969820039189625121753281) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5bef38f576cbffbd
  have hBridge2 : q11EdgeS001G032082F02AtanP3 = N3.frac (2054402674320552208459062860653676098566778007827895279889) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_98fb09d0e2fb284c
  have hBridge3 : q11EdgeS001G032082F02AtanDown = N3.frac (3565449273) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3565449273 : Int) * (3565449273 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12712428518336228529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanDown) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F02AtanDown ^ 2) = (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanDown) := pow_two q11EdgeS001G032082F02AtanDown
  have hBridge10 : (q11EdgeS001G032082F02AtanDown ^ 2) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2054402674320552208459062860653676098566778007827895279889 : Int) * (12712428518336228529 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (26116447145178802957483336888846344219311405167150129969820039189625121753281 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F02AtanP3 * (q11EdgeS001G032082F02AtanDown ^ 2)) = N3.frac (26116447145178802957483336888846344219311405167150129969820039189625121753281) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26116447145178802957483336888846344219311405167150129969820039189625121753281 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (26116447145178802957483336888846344219311405167150129969820039189625121753281 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F02AtanP3 * (q11EdgeS001G032082F02AtanDown ^ 2)) = q11EdgeS001G032082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F02AtanDown ^ 2) 3 q11EdgeS001G032082F02AtanP3 q11EdgeS001G032082F02AtanP4 q11EdgeS001G032082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4a433f3dd829e83f : q11EdgeS001G032082F02AtanP5 = N3.frac (332003467485991795532143631735947134277766996193418596168020632843979413677081551216109571553649) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G032082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F02AtanP5_exact : (q11EdgeS001G032082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G032082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G032082F02AtanP5 = N3.frac (332003467485991795532143631735947134277766996193418596168020632843979413677081551216109571553649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4a433f3dd829e83f
  have hBridge2 : q11EdgeS001G032082F02AtanP4 = N3.frac (26116447145178802957483336888846344219311405167150129969820039189625121753281) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5bef38f576cbffbd
  have hBridge3 : q11EdgeS001G032082F02AtanDown = N3.frac (3565449273) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3565449273 : Int) * (3565449273 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12712428518336228529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanDown) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F02AtanDown ^ 2) = (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanDown) := pow_two q11EdgeS001G032082F02AtanDown
  have hBridge10 : (q11EdgeS001G032082F02AtanDown ^ 2) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26116447145178802957483336888846344219311405167150129969820039189625121753281 : Int) * (12712428518336228529 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (332003467485991795532143631735947134277766996193418596168020632843979413677081551216109571553649 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F02AtanP4 * (q11EdgeS001G032082F02AtanDown ^ 2)) = N3.frac (332003467485991795532143631735947134277766996193418596168020632843979413677081551216109571553649) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (332003467485991795532143631735947134277766996193418596168020632843979413677081551216109571553649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (332003467485991795532143631735947134277766996193418596168020632843979413677081551216109571553649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F02AtanP4 * (q11EdgeS001G032082F02AtanDown ^ 2)) = q11EdgeS001G032082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F02AtanDown ^ 2) 4 q11EdgeS001G032082F02AtanP4 q11EdgeS001G032082F02AtanP5 q11EdgeS001G032082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fca6c0f8851ff40c : q11EdgeS001G032082F02AtanP6 = N3.frac (4220570348255436904532562039269985621048355717148391080372732746649029957256231039458276509409799796908485647852321) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G032082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F02AtanP6_exact : (q11EdgeS001G032082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G032082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G032082F02AtanP6 = N3.frac (4220570348255436904532562039269985621048355717148391080372732746649029957256231039458276509409799796908485647852321) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_fca6c0f8851ff40c
  have hBridge2 : q11EdgeS001G032082F02AtanP5 = N3.frac (332003467485991795532143631735947134277766996193418596168020632843979413677081551216109571553649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4a433f3dd829e83f
  have hBridge3 : q11EdgeS001G032082F02AtanDown = N3.frac (3565449273) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3565449273 : Int) * (3565449273 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12712428518336228529 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanDown) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F02AtanDown ^ 2) = (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanDown) := pow_two q11EdgeS001G032082F02AtanDown
  have hBridge10 : (q11EdgeS001G032082F02AtanDown ^ 2) = N3.frac (12712428518336228529) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (332003467485991795532143631735947134277766996193418596168020632843979413677081551216109571553649 : Int) * (12712428518336228529 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (4220570348255436904532562039269985621048355717148391080372732746649029957256231039458276509409799796908485647852321 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F02AtanP5 * (q11EdgeS001G032082F02AtanDown ^ 2)) = N3.frac (4220570348255436904532562039269985621048355717148391080372732746649029957256231039458276509409799796908485647852321) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4220570348255436904532562039269985621048355717148391080372732746649029957256231039458276509409799796908485647852321 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (4220570348255436904532562039269985621048355717148391080372732746649029957256231039458276509409799796908485647852321 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F02AtanP5 * (q11EdgeS001G032082F02AtanDown ^ 2)) = q11EdgeS001G032082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F02AtanDown ^ 2) 5 q11EdgeS001G032082F02AtanP5 q11EdgeS001G032082F02AtanP6 q11EdgeS001G032082F02AtanP5_exact hBridge19
def q11EdgeS001G032082F02AtanSeries : QI := ⟨((810473877580093640861912058276463539336844694230146693098083092644045957271089279094381549748813925151815903519461225639757674526496708037429131303 : Rat) / (5005 * 2 ^ 481)), ((810473877608514170678964136282179765877479001700820774981714534045476549837677171304736655061509118934695339835075503151624130881113745887948736473 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS001G032082F02AtanShifted : QI := ⟨((810473877580093640861912058276463539336844694230146693098083092644045957271089279094381549748813925151815903519461225639757674526496708037429131303 : Rat) / (5005 * 2 ^ 481)), ((810473877608514170678964136282179765877479001700820774981714534045476549837677171304736655061509118934695339835075503151624130881113745887948736473 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS001G032082F02AtanPositive : QI := ⟨((920770149118197697042088562484043122351120201596438007887689329315518012289715147146266744167785174303630169286186729067635249293197253111163485362964692893546571 : Rat) / (95462799072265625 * 2 ^ 481)), ((920770149118739775631972282747505792443155175672171613377159787888703215816537975401721855878154751007081340336715103752320303962715598740406130175601037396559797 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS001G032082F02AtanValue : QI := ⟨((106161976757 : Rat) / 68719476736), ((849295814057 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c4edd1d0c5b0961c : q11EdgeS001G032082F02AtanSeries.lo = N3.frac (810473877580093640861912058276463539336844694230146693098083092644045957271089279094381549748813925151815903519461225639757674526496708037429131303) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G032082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e058e4172b2fd52 : q11EdgeS001G032082F02AtanSeries.hi = N3.frac (810473877608514170678964136282179765877479001700820774981714534045476549837677171304736655061509118934695339835075503151624130881113745887948736473) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G032082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F02AtanSeries_exact : atser q11EdgeS001G032082F02AtanRatio = q11EdgeS001G032082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G032082F02AtanRatio q11EdgeS001G032082F02AtanDown q11EdgeS001G032082F02AtanUp q11EdgeS001G032082F02AtanH0 q11EdgeS001G032082F02AtanP6 q11EdgeS001G032082F02AtanSeries
    q11EdgeS001G032082F02AtanDown_exact q11EdgeS001G032082F02AtanUp_exact q11EdgeS001G032082F02AtanH0_exact q11EdgeS001G032082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F02AtanDown = N3.frac (3565449273) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G032082F02AtanUp = N3.frac (28523594185) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G032082F02AtanH0 = N3.frac (925681806775371730479834572700036328162631178592861246385615974514463030487427391717763415509175948268247646217613) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_be7f2a7581497d6d
  have hBridge7 : q11EdgeS001G032082F02AtanP6 = N3.frac (4220570348255436904532562039269985621048355717148391080372732746649029957256231039458276509409799796908485647852321) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_fca6c0f8851ff40c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (3565449273 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3565449273 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G032082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (3565449273 : Int) * (925681806775371730479834572700036328162631178592861246385615974514463030487427391717763415509175948268247646217613 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (3300471524996575610744078118393610173321042761481050293915468353989778740036774829440385791013188309582109179190549470645349 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanH0) = N3.frac (3300471524996575610744078118393610173321042761481050293915468353989778740036774829440385791013188309582109179190549470645349) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3565449273 : Int) * (4220570348255436904532562039269985621048355717148391080372732746649029957256231039458276509409799796908485647852321 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (15048229479832704329562993727742567683287313389552124610634644540563077047254450034356546294308148344962907800665991920812633 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanP6) = N3.frac (15048229479832704329562993727742567683287313389552124610634644540563077047254450034356546294308148344962907800665991920812633) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15048229479832704329562993727742567683287313389552124610634644540563077047254450034356546294308148344962907800665991920812633 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (15048229479832704329562993727742567683287313389552124610634644540563077047254450034356546294308148344962907800665991920812633 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanP6) / (13 : Rat)) = N3.frac (15048229479832704329562993727742567683287313389552124610634644540563077047254450034356546294308148344962907800665991920812633) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((3300471524996575610744078118393610173321042761481050293915468353989778740036774829440385791013188309582109179190549470645349 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (15048229479832704329562993727742567683287313389552124610634644540563077047254450034356546294308148344962907800665991920812633 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (810473877580093640861912058276463539336844694230146693098083092644045957271089279094381549748813925151815903519461225639757674526496708037429131303 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanH0) - ((q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanP6) / (13 : Rat))) = N3.frac (810473877580093640861912058276463539336844694230146693098083092644045957271089279094381549748813925151815903519461225639757674526496708037429131303) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((3300471524996575610744078118393610173321042761481050293915468353989778740036774829440385791013188309582109179190549470645349 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (15048229479832704329562993727742567683287313389552124610634644540563077047254450034356546294308148344962907800665991920812633 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (810473877580093640873499194975934721670608199400508470214214323954001093221277955390615119075199851678270444166078499865379113533009521816454858713 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanH0) + ((q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanP6) / (13 : Rat))) = N3.frac (810473877580093640873499194975934721670608199400508470214214323954001093221277955390615119075199851678270444166078499865379113533009521816454858713) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((28523594185 : Int) * 137438953472 - (3565449273 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G032082F02AtanUp - q11EdgeS001G032082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((810473877580093640873499194975934721670608199400508470214214323954001093221277955390615119075199851678270444166078499865379113533009521816454858713 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (810473877608514170678964136282179765877479001700820774981714534045476549837677171304736655061509118934695339835075503151624130881113745887948736473 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanH0) + ((q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G032082F02AtanUp - q11EdgeS001G032082F02AtanDown)) = N3.frac (810473877608514170678964136282179765877479001700820774981714534045476549837677171304736655061509118934695339835075503151624130881113745887948736473) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G032082F02AtanSeries.lo = N3.frac (810473877580093640861912058276463539336844694230146693098083092644045957271089279094381549748813925151815903519461225639757674526496708037429131303) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c4edd1d0c5b0961c
  have hBridge52 : q11EdgeS001G032082F02AtanSeries.hi = N3.frac (810473877608514170678964136282179765877479001700820774981714534045476549837677171304736655061509118934695339835075503151624130881113745887948736473) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2e058e4172b2fd52
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (810473877580093640861912058276463539336844694230146693098083092644045957271089279094381549748813925151815903519461225639757674526496708037429131303 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (810473877580093640861912058276463539336844694230146693098083092644045957271089279094381549748813925151815903519461225639757674526496708037429131303 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanH0) - ((q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanP6) / (13 : Rat))) = q11EdgeS001G032082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (810473877608514170678964136282179765877479001700820774981714534045476549837677171304736655061509118934695339835075503151624130881113745887948736473 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (810473877608514170678964136282179765877479001700820774981714534045476549837677171304736655061509118934695339835075503151624130881113745887948736473 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanH0) + ((q11EdgeS001G032082F02AtanDown * q11EdgeS001G032082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G032082F02AtanUp - q11EdgeS001G032082F02AtanDown)) = q11EdgeS001G032082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4615b274dc48d1db : q11EdgeS001G032082F02AtanShifted.lo = N3.frac (810473877580093640861912058276463539336844694230146693098083092644045957271089279094381549748813925151815903519461225639757674526496708037429131303) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G032082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_16ddefeed82fe300 : q11EdgeS001G032082F02AtanShifted.hi = N3.frac (810473877608514170678964136282179765877479001700820774981714534045476549837677171304736655061509118934695339835075503151624130881113745887948736473) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G032082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F02AtanShifted_exact : atanS q11EdgeS001G032082F02AtanReduced = q11EdgeS001G032082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G032082F02AtanReduced q11EdgeS001G032082F02AtanRatio q11EdgeS001G032082F02AtanIndex q11EdgeS001G032082F02AtanSeries q11EdgeS001G032082F02AtanShifted
    q11EdgeS001G032082F02AtanIndex_exact q11EdgeS001G032082F02AtanRatio_exact q11EdgeS001G032082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F02AtanSeries.lo = N3.frac (810473877580093640861912058276463539336844694230146693098083092644045957271089279094381549748813925151815903519461225639757674526496708037429131303) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c4edd1d0c5b0961c
  have hBridge5 : q11EdgeS001G032082F02AtanSeries.hi = N3.frac (810473877608514170678964136282179765877479001700820774981714534045476549837677171304736655061509118934695339835075503151624130881113745887948736473) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2e058e4172b2fd52
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (810473877580093640861912058276463539336844694230146693098083092644045957271089279094381549748813925151815903519461225639757674526496708037429131303 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (810473877580093640861912058276463539336844694230146693098083092644045957271089279094381549748813925151815903519461225639757674526496708037429131303 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G032082F02AtanSeries.lo) = N3.frac (810473877580093640861912058276463539336844694230146693098083092644045957271089279094381549748813925151815903519461225639757674526496708037429131303) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (810473877608514170678964136282179765877479001700820774981714534045476549837677171304736655061509118934695339835075503151624130881113745887948736473 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (810473877608514170678964136282179765877479001700820774981714534045476549837677171304736655061509118934695339835075503151624130881113745887948736473 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G032082F02AtanSeries.hi) = N3.frac (810473877608514170678964136282179765877479001700820774981714534045476549837677171304736655061509118934695339835075503151624130881113745887948736473) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G032082F02AtanShifted.lo = N3.frac (810473877580093640861912058276463539336844694230146693098083092644045957271089279094381549748813925151815903519461225639757674526496708037429131303) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4615b274dc48d1db
  have hBridge17 : q11EdgeS001G032082F02AtanShifted.hi = N3.frac (810473877608514170678964136282179765877479001700820774981714534045476549837677171304736655061509118934695339835075503151624130881113745887948736473) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_16ddefeed82fe300
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (810473877580093640861912058276463539336844694230146693098083092644045957271089279094381549748813925151815903519461225639757674526496708037429131303 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (810473877580093640861912058276463539336844694230146693098083092644045957271089279094381549748813925151815903519461225639757674526496708037429131303 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G032082F02AtanSeries.lo) = q11EdgeS001G032082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (810473877608514170678964136282179765877479001700820774981714534045476549837677171304736655061509118934695339835075503151624130881113745887948736473 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (810473877608514170678964136282179765877479001700820774981714534045476549837677171304736655061509118934695339835075503151624130881113745887948736473 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G032082F02AtanSeries.hi) = q11EdgeS001G032082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G032082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_50213f89a621ae90 : q11EdgeS001G032082F02AtanPositive.lo = N3.frac (920770149118197697042088562484043122351120201596438007887689329315518012289715147146266744167785174303630169286186729067635249293197253111163485362964692893546571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G032082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c5f52f83cec0459e : q11EdgeS001G032082F02AtanPositive.hi = N3.frac (920770149118739775631972282747505792443155175672171613377159787888703215816537975401721855878154751007081340336715103752320303962715598740406130175601037396559797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G032082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F02AtanPositive_exact : atanP q11EdgeS001G032082F02AtanMagnitude = q11EdgeS001G032082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G032082F02AtanMagnitude q11EdgeS001G032082F02AtanReduced q11EdgeS001G032082F02AtanShifted q11EdgeS001G032082F02AtanPositive
    q11EdgeS001G032082F02AtanReduced_exact q11EdgeS001G032082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F02AtanMagnitude = N3.frac (24568404299258138694029) (637354964050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt7 : (1 : Int) * 637354964050000000000 < (24568404299258138694029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23931049335208138694028 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G032082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G032082F02AtanShifted.lo = N3.frac (810473877580093640861912058276463539336844694230146693098083092644045957271089279094381549748813925151815903519461225639757674526496708037429131303) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4615b274dc48d1db
  have hBridge24 : q11EdgeS001G032082F02AtanShifted.hi = N3.frac (810473877608514170678964136282179765877479001700820774981714534045476549837677171304736655061509118934695339835075503151624130881113745887948736473) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_16ddefeed82fe300
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (810473877608514170678964136282179765877479001700820774981714534045476549837677171304736655061509118934695339835075503151624130881113745887948736473 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (920770149118197697042088562484043122351120201596438007887689329315518012289715147146266744167785174303630169286186729067635249293197253111163485362964692893546571 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082F02AtanShifted.hi) = N3.frac (920770149118197697042088562484043122351120201596438007887689329315518012289715147146266744167785174303630169286186729067635249293197253111163485362964692893546571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (810473877580093640861912058276463539336844694230146693098083092644045957271089279094381549748813925151815903519461225639757674526496708037429131303 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (920770149118739775631972282747505792443155175672171613377159787888703215816537975401721855878154751007081340336715103752320303962715598740406130175601037396559797 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082F02AtanShifted.lo) = N3.frac (920770149118739775631972282747505792443155175672171613377159787888703215816537975401721855878154751007081340336715103752320303962715598740406130175601037396559797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G032082F02AtanPositive.lo = N3.frac (920770149118197697042088562484043122351120201596438007887689329315518012289715147146266744167785174303630169286186729067635249293197253111163485362964692893546571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_50213f89a621ae90
  have hBridge46 : q11EdgeS001G032082F02AtanPositive.hi = N3.frac (920770149118739775631972282747505792443155175672171613377159787888703215816537975401721855878154751007081340336715103752320303962715598740406130175601037396559797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c5f52f83cec0459e
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (920770149118197697042088562484043122351120201596438007887689329315518012289715147146266744167785174303630169286186729067635249293197253111163485362964692893546571 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (920770149118197697042088562484043122351120201596438007887689329315518012289715147146266744167785174303630169286186729067635249293197253111163485362964692893546571 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082F02AtanShifted.hi) = q11EdgeS001G032082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (920770149118739775631972282747505792443155175672171613377159787888703215816537975401721855878154751007081340336715103752320303962715598740406130175601037396559797 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (920770149118739775631972282747505792443155175672171613377159787888703215816537975401721855878154751007081340336715103752320303962715598740406130175601037396559797 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082F02AtanShifted.lo) = q11EdgeS001G032082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G032082F02AtanValue_exact : atanI q11EdgeS001G032082F02AtanArgument = q11EdgeS001G032082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G032082F02AtanArgument q11EdgeS001G032082F02AtanMagnitude q11EdgeS001G032082F02AtanPositive q11EdgeS001G032082F02AtanValue
    q11EdgeS001G032082F02AtanMagnitude_exact q11EdgeS001G032082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F02AtanArgument = N3.frac (24568404299258138694029) (637354964050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt7 : (0 : Int) * 637354964050000000000 ≤ (24568404299258138694029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24568404299258138694029 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G032082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082F02AtanPositive.lo = N3.frac (920770149118197697042088562484043122351120201596438007887689329315518012289715147146266744167785174303630169286186729067635249293197253111163485362964692893546571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_50213f89a621ae90
  have hBridge10 : q11EdgeS001G032082F02AtanPositive.hi = N3.frac (920770149118739775631972282747505792443155175672171613377159787888703215816537975401721855878154751007081340336715103752320303962715598740406130175601037396559797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c5f52f83cec0459e
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1698591628112 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (920770149118197697042088562484043122351120201596438007887689329315518012289715147146266744167785174303630169286186729067635249293197253111163485362964692893546571 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 374260475761014964136134301434685515135871496712104233753933810648425661201045060677385210902519017681733836911596501832728974791499889304997268599329765873156096 rfl
  have hInt13 : (920770149118197697042088562484043122351120201596438007887689329315518012289715147146266744167785174303630169286186729067635249293197253111163485362964692893546571 : Int) * 1099511627776 < ((1698591628112 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 221761233464889161766609768050589652721174008965621772183645557291522823326273013690219313550940810338550197445956604383385722408315398016397931400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS001G032082F02AtanPositive.lo) = N3.frac (1698591628112) 1099511627776 := root129_rdn_cert (1698591628112 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1698591628114 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (920770149118739775631972282747505792443155175672171613377159787888703215816537975401721855878154751007081340336715103752320303962715598740406130175601037396559797 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 374260479280678831675866203054056425610643664107451361884391997603301149385263214678153426208744308361310996987738593198280210294839986000791747045711621990121471 rfl
  have hInt17 : (920770149118739775631972282747505792443155175672171613377159787888703215816537975401721855878154751007081340336715103752320303962715598740406130175601037396559797 : Int) * 1099511627776 ≤ (1698591628114 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 221761229945225294226877866431218742246401841570274644053187370336647335142054859689451098244715519658973037369814513017834486904975301320603452954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS001G032082F02AtanPositive.hi) = N3.frac (1698591628114) 1099511627776 := root129_rup_cert (1698591628114 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G032082F02AtanValue.lo = N3.frac (106161976757) (68719476736) := rfl
  have hBridge20 : q11EdgeS001G032082F02AtanValue.hi = N3.frac (849295814057) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1698591628112 : Int) * 68719476736 = (106161976757 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G032082F02AtanPositive.lo) = q11EdgeS001G032082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1698591628114 : Int) * 549755813888 = (849295814057 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G032082F02AtanPositive.hi) = q11EdgeS001G032082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G032082F02 : EV := ⟨⟨((413771475 : Rat) / 134217728), ((3389615923319 : Rat) / 1099511627776)⟩, ⟨((3494832887595 : Rat) / 2199023255552), ((3494832887643 : Rat) / 2199023255552)⟩, ⟨((106161976757 : Rat) / 68719476736), ((849295814057 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G032082F02AtU_exact : edge q11EdgeS001G032082F02U q11EdgeS001G032082Y = q11EdgeS001G032082F02 := by
  refine q11Edge082_exact q11EdgeS001G032082F02U q11EdgeS001G032082Y q11EdgeS001G032082F02LogArgument q11EdgeS001G032082F02AtanArgument q11EdgeS001G032082F02LogValue q11EdgeS001G032082F02AtanValue q11EdgeS001G032082F02
    q11EdgeS001G032082F02LogArgument_exact q11EdgeS001G032082F02AtanArgument_exact q11EdgeS001G032082F02LogValue_exact q11EdgeS001G032082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F02U = N3.frac (24568404299258138694029) (5015492509685138605000) := rfl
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
  have hInt18 : (0 : Int) * 5015492509685138605000 ≤ (24568404299258138694029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24568404299258138694029 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G032082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003098501937027721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003098501937027720 rfl
  have hInt22 : (0 : Int) * 1003098501937027721 ≤ (127470992810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127470992810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G032082F02LogValue.lo = N3.frac (3494832887595) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G032082F02LogValue.hi = N3.frac (3494832887643) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3494832887595 : Int) * (2199023255552 : Int) = (3494832887595 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F02LogValue.lo) = N3.frac (3494832887595) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3494832887643 : Int) * (2199023255552 : Int) = (3494832887643 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F02LogValue.hi) = N3.frac (3494832887643) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G032082F02AtanValue.lo = N3.frac (106161976757) (68719476736) := rfl
  have hBridge37 : q11EdgeS001G032082F02AtanValue.hi = N3.frac (849295814057) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3494832887595 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1295809632043 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F02LogValue.lo) - (1 : Rat)) = N3.frac (1295809632043) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11029184666844484385639455784960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24568404299258138694029 : Int) * (1295809632043 : Int) * (11029184666844484385639455784960000 : Int) = (31835974934905347958982779051171247 : Int) * 5015492509685138605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F02LogValue.lo) - (1 : Rat))) = N3.frac (31835974934905347958982779051171247) (11029184666844484385639455784960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538534407560765839142551552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (127470992810000000 : Int) * (106161976757 : Int) * (538534407560765839142551552 : Int) = (105723223249116672790390625 : Int) * 1003098501937027721 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS001G032082Y * q11EdgeS001G032082F02AtanValue.lo) = N3.frac (105723223249116672790390625) (538534407560765839142551552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11029184666844484385639455784960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538534407560765839142551552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11029184666844484385639455784960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31835974934905347958982779051171247 : Int) * 538534407560765839142551552 + (105723223249116672790390625 : Int) * 11029184666844484385639455784960000) * (11029184666844484385639455784960000 : Int) = (34001186547047257417729979051171247 : Int) * 11029184666844484385639455784960000 * 538534407560765839142551552 := rfl
  have hBridge57 : ((q11EdgeS001G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F02AtanValue.lo)) = N3.frac (34001186547047257417729979051171247) (11029184666844484385639455784960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3494832887643 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1295809632091 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F02LogValue.hi) - (1 : Rat)) = N3.frac (1295809632091) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11029184666844484385639455784960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24568404299258138694029 : Int) * (1295809632091 : Int) * (11029184666844484385639455784960000 : Int) = (31835974936084631365347169708484639 : Int) * 5015492509685138605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F02LogValue.hi) - (1 : Rat))) = N3.frac (31835974936084631365347169708484639) (11029184666844484385639455784960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4308275260486126713140412416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (127470992810000000 : Int) * (849295814057 : Int) * (4308275260486126713140412416 : Int) = (845785785993929249454453125 : Int) * 1003098501937027721 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G032082Y * q11EdgeS001G032082F02AtanValue.hi) = N3.frac (845785785993929249454453125) (4308275260486126713140412416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11029184666844484385639455784960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4308275260486126713140412416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11029184666844484385639455784960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31835974936084631365347169708484639 : Int) * 4308275260486126713140412416 + (845785785993929249454453125 : Int) * 11029184666844484385639455784960000) * (11029184666844484385639455784960000 : Int) = (34001186548229090243950569708484639 : Int) * 11029184666844484385639455784960000 * 4308275260486126713140412416 := rfl
  have hBridge77 : ((q11EdgeS001G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F02AtanValue.hi)) = N3.frac (34001186548229090243950569708484639) (11029184666844484385639455784960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11029184666844484385639455784960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3389615923200 : Int) * 11029184666844484385639455784960000 ≤ (34001186547047257417729979051171247 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10011438107510926504906713225756672 rfl
  have hInt80 : (34001186547047257417729979051171247 : Int) * 1099511627776 < ((3389615923200 : Int)+1) * 11029184666844484385639455784960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1017746559333557880732742559203327 rfl
  have hBridge81 : (rdn ((q11EdgeS001G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F02AtanValue.lo))) = N3.frac (3389615923200) 1099511627776 := root129_rdn_cert (3389615923200 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11029184666844484385639455784960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3389615923319 : Int)-1) * 11029184666844484385639455784960000 < (34001186548229090243950569708484639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8006581936773936670276367484452863 rfl
  have hInt84 : (34001186548229090243950569708484639 : Int) * 1099511627776 ≤ (3389615923319 : Int) * 11029184666844484385639455784960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3022602730070547715363088300507136 rfl
  have hBridge85 : (rup ((q11EdgeS001G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F02AtanValue.hi))) = N3.frac (3389615923319) 1099511627776 := root129_rup_cert (3389615923319 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G032082F02.g.lo = N3.frac (413771475) (134217728) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3389615923200 : Int) * 134217728 = (413771475 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F02AtanValue.lo))) = q11EdgeS001G032082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G032082F02.g.hi = N3.frac (3389615923319) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3389615923319 : Int) * 1099511627776 = (3389615923319 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F02AtanValue.hi))) = q11EdgeS001G032082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G032082F02.l.lo = N3.frac (3494832887595) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3494832887595 : Int) * 2199023255552 = (3494832887595 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F02LogValue.lo) = q11EdgeS001G032082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G032082F02.l.hi = N3.frac (3494832887643) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3494832887643 : Int) * 2199023255552 = (3494832887643 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F02LogValue.hi) = q11EdgeS001G032082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G032082F02.a.lo = N3.frac (106161976757) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (106161976757 : Int) * 68719476736 = (106161976757 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS001G032082F02AtanValue.lo = q11EdgeS001G032082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G032082F02.a.hi = N3.frac (849295814057) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (849295814057 : Int) * 549755813888 = (849295814057 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G032082F02AtanValue.hi = q11EdgeS001G032082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G032082F02_exact : edge (q11EdgeS001G032082X + frequencyEdge 2) q11EdgeS001G032082Y = q11EdgeS001G032082F02 := by
  rw [q11EdgeS001G032082F02U_exact]
  exact q11EdgeS001G032082F02AtU_exact

end Li2Lean.P0.Q11Data
end
