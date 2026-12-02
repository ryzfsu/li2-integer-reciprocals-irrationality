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
def q11EdgeS001G032082F03U : Rat := ((29583896808943277299029 : Rat) / 5015492509685138605000)
def q11EdgeS001G032082F03LogArgument : Rat := ((875613171752403402208898061261727445484342841 : Rat) / 25155165114707730163477834798061346025000000)
def q11EdgeS001G032082F03AtanArgument : Rat := ((29583896808943277299029 : Rat) / 637354964050000000000)
theorem q11EdgeS001G032082F03U_exact : q11EdgeS001G032082X + frequencyEdge 3 = q11EdgeS001G032082F03U := by
  have hBridge1 : q11EdgeS001G032082X = N3.frac (12029673025045292181529) (5015492509685138605000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029673025045292181529 : Int) * 2 + (7 : Int) * 5015492509685138605000) * (5015492509685138605000 : Int) = (29583896808943277299029 : Int) * 5015492509685138605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G032082X + frequencyEdge 3) = N3.frac (29583896808943277299029) (5015492509685138605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G032082F03U = N3.frac (29583896808943277299029) (5015492509685138605000) := rfl
  have hInt9 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29583896808943277299029 : Int) * 5015492509685138605000 = (29583896808943277299029 : Int) * 5015492509685138605000 := rfl
  have hBridge12 : (q11EdgeS001G032082X + frequencyEdge 3) = q11EdgeS001G032082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G032082F03LogArgument_exact : q11EdgeS001G032082F03U ^ 2 + q11EdgeS001G032082Y ^ 2 = q11EdgeS001G032082F03LogArgument := by
  have hBridge1 : q11EdgeS001G032082F03U = N3.frac (29583896808943277299029) (5015492509685138605000) := rfl
  have hInt2 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29583896808943277299029 : Int) * (29583896808943277299029 : Int) * (25155165114707730163477834798061346025000000 : Int) = (875206950402204225416495561261727445484342841 : Int) * 5015492509685138605000 * 5015492509685138605000 := rfl
  have hBridge6 : (q11EdgeS001G032082F03U * q11EdgeS001G032082F03U) = N3.frac (875206950402204225416495561261727445484342841) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F03U ^ 2) = (q11EdgeS001G032082F03U * q11EdgeS001G032082F03U) := pow_two q11EdgeS001G032082F03U
  have hBridge8 : (q11EdgeS001G032082F03U ^ 2) = N3.frac (875206950402204225416495561261727445484342841) (25155165114707730163477834798061346025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((875206950402204225416495561261727445484342841 : Int) * 1006206604588309206539113391922453841 + (16248854007967071696100000000000000 : Int) * 25155165114707730163477834798061346025000000) * (25155165114707730163477834798061346025000000 : Int) = (875613171752403402208898061261727445484342841 : Int) * 25155165114707730163477834798061346025000000 * 1006206604588309206539113391922453841 := rfl
  have hBridge21 : ((q11EdgeS001G032082F03U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = N3.frac (875613171752403402208898061261727445484342841) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G032082F03LogArgument = N3.frac (875613171752403402208898061261727445484342841) (25155165114707730163477834798061346025000000) := rfl
  have hInt23 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (875613171752403402208898061261727445484342841 : Int) * 25155165114707730163477834798061346025000000 = (875613171752403402208898061261727445484342841 : Int) * 25155165114707730163477834798061346025000000 := rfl
  have hBridge26 : ((q11EdgeS001G032082F03U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = q11EdgeS001G032082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G032082F03AtanArgument_exact : q11EdgeS001G032082F03U / q11EdgeS001G032082Y = q11EdgeS001G032082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G032082F03U = N3.frac (29583896808943277299029) (5015492509685138605000) := rfl
  have hBridge2 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (127470992810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29583896808943277299029 : Int) * 1003098501937027721 * (637354964050000000000 : Int) = (29583896808943277299029 : Int) * 5015492509685138605000 * (127470992810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G032082F03U / q11EdgeS001G032082Y) = N3.frac (29583896808943277299029) (637354964050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G032082F03AtanArgument = N3.frac (29583896808943277299029) (637354964050000000000) := rfl
  have hInt10 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29583896808943277299029 : Int) * 637354964050000000000 = (29583896808943277299029 : Int) * 637354964050000000000 := rfl
  have hBridge13 : (q11EdgeS001G032082F03U / q11EdgeS001G032082Y) = q11EdgeS001G032082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G032082F03LogK : Int := 5
def q11EdgeS001G032082F03LogDown : Rat := ((1196010415983 : Rat) / 1099511627776)
def q11EdgeS001G032082F03LogUp : Rat := ((74750650999 : Rat) / 68719476736)
def q11EdgeS001G032082F03LogY : Rat := ((96498788207 : Rat) / 2295522043759)
theorem q11EdgeS001G032082F03LogK_exact : logRed q11EdgeS001G032082F03LogArgument = q11EdgeS001G032082F03LogK := by
  have hBridge1 : q11EdgeS001G032082F03LogArgument = N3.frac (875613171752403402208898061261727445484342841) (25155165114707730163477834798061346025000000) := rfl
  have hInt2 : (25155165114707730163477834798061346025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10163326899638584022173031090852661616421239 : Int) * 875613171752403402208898061261727445484342841 + (353770005546332401735921445413075231118513366 : Int) * 25155165114707730163477834798061346025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G032082F03LogArgument.num = (875613171752403402208898061261727445484342841 : Int) ∧ q11EdgeS001G032082F03LogArgument.den = (25155165114707730163477834798061346025000000 : Nat) := N3.canonical hInt2 (-10163326899638584022173031090852661616421239) (353770005546332401735921445413075231118513366) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 875613171752403402208898061261727445484342841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (875613171752403402208898061261727445484342841 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 875613171752403402208898061261727445484342841 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25155165114707730163477834798061346025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25155165114707730163477834798061346025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25155165114707730163477834798061346025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (804965283670647365231290713537963072800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (875613171752403402208898061261727445484342841 : Int) * 1 * (804965283670647365231290713537963072800000000 : Int) = (875613171752403402208898061261727445484342841 : Int) * 25155165114707730163477834798061346025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G032082F03LogArgument / pow2z (5 : Int)) = N3.frac (875613171752403402208898061261727445484342841) (804965283670647365231290713537963072800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (804965283670647365231290713537963072800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 804965283670647365231290713537963072799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (875613171752403402208898061261727445484342841 : Int) * 3 ≤ (4 : Int) * 804965283670647365231290713537963072800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 593021619425379254298468670366669954746971477 rfl
  have hBridge42 : (q11EdgeS001G032082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (804965283670647365231290713537963072800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 804965283670647365231290713537963072799999999 rfl
  have hInt45 : (2 : Int) * 804965283670647365231290713537963072800000000 ≤ (875613171752403402208898061261727445484342841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016908947915915476164112756709256190853028523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G032082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G032082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G032082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 875613171752403402208898061261727445484342841 : Int) - (Nat.log2 25155165114707730163477834798061346025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G032082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G032082F03LogDown_exact : rdn (q11EdgeS001G032082F03LogArgument / pow2z q11EdgeS001G032082F03LogK) = q11EdgeS001G032082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G032082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G032082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F03LogArgument = N3.frac (875613171752403402208898061261727445484342841) (25155165114707730163477834798061346025000000) := rfl
  have hInt10 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (804965283670647365231290713537963072800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (875613171752403402208898061261727445484342841 : Int) * 1 * (804965283670647365231290713537963072800000000 : Int) = (875613171752403402208898061261727445484342841 : Int) * 25155165114707730163477834798061346025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F03LogArgument / pow2z q11EdgeS001G032082F03LogK) = N3.frac (875613171752403402208898061261727445484342841) (804965283670647365231290713537963072800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (804965283670647365231290713537963072800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1196010415983 : Int) * 804965283670647365231290713537963072800000000 ≤ (875613171752403402208898061261727445484342841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 786774745727004022588407592123185267162351616 rfl
  have hInt18 : (875613171752403402208898061261727445484342841 : Int) * 1099511627776 < ((1196010415983 : Int)+1) * 804965283670647365231290713537963072800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18190537943643342642883121414777805637648383 rfl
  have hBridge19 : (rdn (q11EdgeS001G032082F03LogArgument / pow2z q11EdgeS001G032082F03LogK)) = N3.frac (1196010415983) 1099511627776 := root129_rdn_cert (1196010415983 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082F03LogDown = N3.frac (1196010415983) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196010415983 : Int) * 1099511627776 = (1196010415983 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G032082F03LogArgument / pow2z q11EdgeS001G032082F03LogK)) = q11EdgeS001G032082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082F03LogUp_exact : rup (q11EdgeS001G032082F03LogArgument / pow2z q11EdgeS001G032082F03LogK) = q11EdgeS001G032082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G032082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G032082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F03LogArgument = N3.frac (875613171752403402208898061261727445484342841) (25155165114707730163477834798061346025000000) := rfl
  have hInt10 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (804965283670647365231290713537963072800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (875613171752403402208898061261727445484342841 : Int) * 1 * (804965283670647365231290713537963072800000000 : Int) = (875613171752403402208898061261727445484342841 : Int) * 25155165114707730163477834798061346025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F03LogArgument / pow2z q11EdgeS001G032082F03LogK) = N3.frac (875613171752403402208898061261727445484342841) (804965283670647365231290713537963072800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (804965283670647365231290713537963072800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1196010415984 : Int)-1) * 804965283670647365231290713537963072800000000 < (875613171752403402208898061261727445484342841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 786774745727004022588407592123185267162351615 rfl
  have hInt18 : (875613171752403402208898061261727445484342841 : Int) * 1099511627776 ≤ (1196010415984 : Int) * 804965283670647365231290713537963072800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18190537943643342642883121414777805637648384 rfl
  have hBridge19 : (rup (q11EdgeS001G032082F03LogArgument / pow2z q11EdgeS001G032082F03LogK)) = N3.frac (1196010415984) 1099511627776 := root129_rup_cert (1196010415984 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082F03LogUp = N3.frac (74750650999) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196010415984 : Int) * 68719476736 = (74750650999 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G032082F03LogArgument / pow2z q11EdgeS001G032082F03LogK)) = q11EdgeS001G032082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082F03LogY_exact : logCoordinate q11EdgeS001G032082F03LogDown = q11EdgeS001G032082F03LogY := by
  have hBridge1 : q11EdgeS001G032082F03LogDown = N3.frac (1196010415983) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1196010415983 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (96498788207 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G032082F03LogDown - (1 : Rat)) = N3.frac (96498788207) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1196010415983 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2295522043759 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G032082F03LogDown + (1 : Rat)) = N3.frac (2295522043759) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96498788207 : Int) * 1099511627776 * (2295522043759 : Int) = (96498788207 : Int) * 1099511627776 * (2295522043759 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G032082F03LogDown - (1 : Rat)) / (q11EdgeS001G032082F03LogDown + (1 : Rat))) = N3.frac (96498788207) (2295522043759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G032082F03LogDown = ((q11EdgeS001G032082F03LogDown - (1 : Rat)) / (q11EdgeS001G032082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G032082F03LogDown = N3.frac (96498788207) (2295522043759) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G032082F03LogY = N3.frac (96498788207) (2295522043759) := rfl
  have hInt23 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96498788207 : Int) * 2295522043759 = (96498788207 : Int) * 2295522043759 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G032082F03LogDown = q11EdgeS001G032082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G032082F03LogH0 : Rat := ((2012222018072007324473443022626891960693909114956004234232166928943504422917667337306013356843059675432699022228728711223210164 : Rat) / 2011036139482956687457698338155031754805579441259038439166245482240094062029871103671501291015878576447932090002488927512028495)
def q11EdgeS001G032082F03LogH1 : Rat := ((127349284309494399875034374321124299926225689452341492789562063038750853240472716104703073406890666181 : Rat) / 381642682650041225806365447573279186684752633037700187697881254731045327295049934072541458027311126895)
def q11EdgeS001G032082F03LogH2 : Rat := ((14503492870033508617508114900719531263820303911670376969546528320706936865184 : Rat) / 72425917347147930566904558228425730842320316182012321743184686629710735313295)
def q11EdgeS001G032082F03LogH3 : Rat := ((393242459147863461609765651740790041508674361502745 : Rat) / 2748913442884445619838435023284289787458360912949539)
def q11EdgeS001G032082F03LogH4 : Rat := ((58047444132347234399824532 : Rat) / 521672723884966134774158019)
def q11EdgeS001G032082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082F03LogP1 : Rat := ((9312016125419442274849 : Rat) / 5269421453383496310850081)
def q11EdgeS001G032082F03LogP2 : Rat := ((86713644320071722078977071702180504057972801 : Rat) / 27766802453378238584226616396811007954124857706561)
def q11EdgeS001G032082F03LogP3 : Rat := ((807478854202393905390010966175629094042145832979109712426808382049 : Rat) / 146314984539692789024049612582678244125899628650529942915524619453961081441)
def q11EdgeS001G032082F03LogP4 : Rat := ((7519256111267906828092622634092647187953365687171733031128716320400499252304253655785601 : Rat) / 770995318484931769305788782976321589262126531389293308480568191375849146050605927419275672782446721)
def q11EdgeS001G032082F03LogP5 : Rat := ((70019434159285436466678561263872454975475973506504406202419025125626458399065631601907535813277962093658649249 : Rat) / 4062699271682740782742824925565720716778948366179875634679283802505240529353274956912123820234098134238246646469674601034401)
def q11EdgeS001G032082F03LogP6 : Rat := ((652022099984010913602784248968880197198745819916545793774587039412198312404150496127399905427416452912565347772530114763285145438401 : Rat) / 21408074700850539873206695885038857911666809492452651543001685151825497821406552026547280900958241998631985791899284682462266304279655421082234636481)
theorem q11EdgeS001G032082F03LogH6_exact : hsum (q11EdgeS001G032082F03LogY ^ 2) 6 0 = q11EdgeS001G032082F03LogH6 := by
  have hBridge1 : q11EdgeS001G032082F03LogY = N3.frac (96498788207) (2295522043759) := rfl
  have hInt2 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96498788207 : Int) * (96498788207 : Int) * (5269421453383496310850081 : Int) = (9312016125419442274849 : Int) * 2295522043759 * 2295522043759 := rfl
  have hBridge6 : (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) = N3.frac (9312016125419442274849) (5269421453383496310850081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F03LogY ^ 2) = (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) := pow_two q11EdgeS001G032082F03LogY
  have hBridge8 : (q11EdgeS001G032082F03LogY ^ 2) = N3.frac (9312016125419442274849) (5269421453383496310850081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G032082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G032082F03LogH5_exact : hsum (q11EdgeS001G032082F03LogY ^ 2) 5 1 = q11EdgeS001G032082F03LogH5 := by
  have hBridge1 : q11EdgeS001G032082F03LogY = N3.frac (96498788207) (2295522043759) := rfl
  have hInt2 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96498788207 : Int) * (96498788207 : Int) * (5269421453383496310850081 : Int) = (9312016125419442274849 : Int) * 2295522043759 * 2295522043759 := rfl
  have hBridge6 : (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) = N3.frac (9312016125419442274849) (5269421453383496310850081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F03LogY ^ 2) = (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) := pow_two q11EdgeS001G032082F03LogY
  have hBridge8 : (q11EdgeS001G032082F03LogY ^ 2) = N3.frac (9312016125419442274849) (5269421453383496310850081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9312016125419442274849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5269421453383496310850081 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G032082F03LogY ^ 2) * q11EdgeS001G032082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082F03LogY ^ 2) * q11EdgeS001G032082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082F03LogY ^ 2) * q11EdgeS001G032082F03LogH6)) = q11EdgeS001G032082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F03LogY ^ 2) 5 0 q11EdgeS001G032082F03LogH6 q11EdgeS001G032082F03LogH5 q11EdgeS001G032082F03LogH6_exact hBridge32
theorem q11EdgeS001G032082F03LogH4_exact : hsum (q11EdgeS001G032082F03LogY ^ 2) 4 2 = q11EdgeS001G032082F03LogH4 := by
  have hBridge1 : q11EdgeS001G032082F03LogY = N3.frac (96498788207) (2295522043759) := rfl
  have hInt2 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96498788207 : Int) * (96498788207 : Int) * (5269421453383496310850081 : Int) = (9312016125419442274849 : Int) * 2295522043759 * 2295522043759 := rfl
  have hBridge6 : (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) = N3.frac (9312016125419442274849) (5269421453383496310850081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F03LogY ^ 2) = (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) := pow_two q11EdgeS001G032082F03LogY
  have hBridge8 : (q11EdgeS001G032082F03LogY ^ 2) = N3.frac (9312016125419442274849) (5269421453383496310850081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F03LogH4 = N3.frac (58047444132347234399824532) (521672723884966134774158019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57963635987218459419350891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9312016125419442274849 : Int) * (1 : Int) * (57963635987218459419350891 : Int) = (9312016125419442274849 : Int) * 5269421453383496310850081 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G032082F03LogY ^ 2) * q11EdgeS001G032082F03LogH5) = N3.frac (9312016125419442274849) (57963635987218459419350891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57963635987218459419350891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (521672723884966134774158019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57963635987218459419350891 + (9312016125419442274849 : Int) * 9) * (521672723884966134774158019 : Int) = (58047444132347234399824532 : Int) * 9 * 57963635987218459419350891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082F03LogY ^ 2) * q11EdgeS001G032082F03LogH5)) = N3.frac (58047444132347234399824532) (521672723884966134774158019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (521672723884966134774158019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (521672723884966134774158019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58047444132347234399824532 : Int) * 521672723884966134774158019 = (58047444132347234399824532 : Int) * 521672723884966134774158019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082F03LogY ^ 2) * q11EdgeS001G032082F03LogH5)) = q11EdgeS001G032082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F03LogY ^ 2) 4 1 q11EdgeS001G032082F03LogH5 q11EdgeS001G032082F03LogH4 q11EdgeS001G032082F03LogH5_exact hBridge32
theorem q11EdgeS001G032082F03LogH3_exact : hsum (q11EdgeS001G032082F03LogY ^ 2) 3 3 = q11EdgeS001G032082F03LogH3 := by
  have hBridge1 : q11EdgeS001G032082F03LogY = N3.frac (96498788207) (2295522043759) := rfl
  have hInt2 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96498788207 : Int) * (96498788207 : Int) * (5269421453383496310850081 : Int) = (9312016125419442274849 : Int) * 2295522043759 * 2295522043759 := rfl
  have hBridge6 : (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) = N3.frac (9312016125419442274849) (5269421453383496310850081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F03LogY ^ 2) = (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) := pow_two q11EdgeS001G032082F03LogY
  have hBridge8 : (q11EdgeS001G032082F03LogY ^ 2) = N3.frac (9312016125419442274849) (5269421453383496310850081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F03LogH3 = N3.frac (393242459147863461609765651740790041508674361502745) (2748913442884445619838435023284289787458360912949539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F03LogH4 = N3.frac (58047444132347234399824532) (521672723884966134774158019) := rfl
  have hInt19 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (521672723884966134774158019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2748913442884445619838435023284289787458360912949539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9312016125419442274849 : Int) * (58047444132347234399824532 : Int) * (2748913442884445619838435023284289787458360912949539 : Int) = (540538735799801632846362700177214728908516795668 : Int) * 5269421453383496310850081 * 521672723884966134774158019 := rfl
  have hBridge23 : ((q11EdgeS001G032082F03LogY ^ 2) * q11EdgeS001G032082F03LogH4) = N3.frac (540538735799801632846362700177214728908516795668) (2748913442884445619838435023284289787458360912949539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2748913442884445619838435023284289787458360912949539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2748913442884445619838435023284289787458360912949539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2748913442884445619838435023284289787458360912949539 + (540538735799801632846362700177214728908516795668 : Int) * 7) * (2748913442884445619838435023284289787458360912949539 : Int) = (393242459147863461609765651740790041508674361502745 : Int) * 7 * 2748913442884445619838435023284289787458360912949539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082F03LogY ^ 2) * q11EdgeS001G032082F03LogH4)) = N3.frac (393242459147863461609765651740790041508674361502745) (2748913442884445619838435023284289787458360912949539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2748913442884445619838435023284289787458360912949539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2748913442884445619838435023284289787458360912949539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (393242459147863461609765651740790041508674361502745 : Int) * 2748913442884445619838435023284289787458360912949539 = (393242459147863461609765651740790041508674361502745 : Int) * 2748913442884445619838435023284289787458360912949539 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082F03LogY ^ 2) * q11EdgeS001G032082F03LogH4)) = q11EdgeS001G032082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F03LogY ^ 2) 3 2 q11EdgeS001G032082F03LogH4 q11EdgeS001G032082F03LogH3 q11EdgeS001G032082F03LogH4_exact hBridge32
theorem q11EdgeS001G032082F03LogH2_exact : hsum (q11EdgeS001G032082F03LogY ^ 2) 2 4 = q11EdgeS001G032082F03LogH2 := by
  have hBridge1 : q11EdgeS001G032082F03LogY = N3.frac (96498788207) (2295522043759) := rfl
  have hInt2 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96498788207 : Int) * (96498788207 : Int) * (5269421453383496310850081 : Int) = (9312016125419442274849 : Int) * 2295522043759 * 2295522043759 := rfl
  have hBridge6 : (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) = N3.frac (9312016125419442274849) (5269421453383496310850081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F03LogY ^ 2) = (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) := pow_two q11EdgeS001G032082F03LogY
  have hBridge8 : (q11EdgeS001G032082F03LogY ^ 2) = N3.frac (9312016125419442274849) (5269421453383496310850081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F03LogH2 = N3.frac (14503492870033508617508114900719531263820303911670376969546528320706936865184) (72425917347147930566904558228425730842320316182012321743184686629710735313295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F03LogH3 = N3.frac (393242459147863461609765651740790041508674361502745) (2748913442884445619838435023284289787458360912949539) := rfl
  have hInt19 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2748913442884445619838435023284289787458360912949539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14485183469429586113380911645685146168464063236402464348636937325942147062659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9312016125419442274849 : Int) * (393242459147863461609765651740790041508674361502745 : Int) * (14485183469429586113380911645685146168464063236402464348636937325942147062659 : Int) = (3661880120784500825440651006877019071248135053582524181918198952957960505 : Int) * 5269421453383496310850081 * 2748913442884445619838435023284289787458360912949539 := rfl
  have hBridge23 : ((q11EdgeS001G032082F03LogY ^ 2) * q11EdgeS001G032082F03LogH3) = N3.frac (3661880120784500825440651006877019071248135053582524181918198952957960505) (14485183469429586113380911645685146168464063236402464348636937325942147062659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14485183469429586113380911645685146168464063236402464348636937325942147062659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72425917347147930566904558228425730842320316182012321743184686629710735313295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14485183469429586113380911645685146168464063236402464348636937325942147062659 + (3661880120784500825440651006877019071248135053582524181918198952957960505 : Int) * 5) * (72425917347147930566904558228425730842320316182012321743184686629710735313295 : Int) = (14503492870033508617508114900719531263820303911670376969546528320706936865184 : Int) * 5 * 14485183469429586113380911645685146168464063236402464348636937325942147062659 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082F03LogY ^ 2) * q11EdgeS001G032082F03LogH3)) = N3.frac (14503492870033508617508114900719531263820303911670376969546528320706936865184) (72425917347147930566904558228425730842320316182012321743184686629710735313295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72425917347147930566904558228425730842320316182012321743184686629710735313295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72425917347147930566904558228425730842320316182012321743184686629710735313295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14503492870033508617508114900719531263820303911670376969546528320706936865184 : Int) * 72425917347147930566904558228425730842320316182012321743184686629710735313295 = (14503492870033508617508114900719531263820303911670376969546528320706936865184 : Int) * 72425917347147930566904558228425730842320316182012321743184686629710735313295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082F03LogY ^ 2) * q11EdgeS001G032082F03LogH3)) = q11EdgeS001G032082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F03LogY ^ 2) 2 3 q11EdgeS001G032082F03LogH3 q11EdgeS001G032082F03LogH2 q11EdgeS001G032082F03LogH3_exact hBridge32
theorem q11EdgeS001G032082F03LogH1_exact : hsum (q11EdgeS001G032082F03LogY ^ 2) 1 5 = q11EdgeS001G032082F03LogH1 := by
  have hBridge1 : q11EdgeS001G032082F03LogY = N3.frac (96498788207) (2295522043759) := rfl
  have hInt2 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96498788207 : Int) * (96498788207 : Int) * (5269421453383496310850081 : Int) = (9312016125419442274849 : Int) * 2295522043759 * 2295522043759 := rfl
  have hBridge6 : (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) = N3.frac (9312016125419442274849) (5269421453383496310850081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F03LogY ^ 2) = (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) := pow_two q11EdgeS001G032082F03LogY
  have hBridge8 : (q11EdgeS001G032082F03LogY ^ 2) = N3.frac (9312016125419442274849) (5269421453383496310850081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F03LogH1 = N3.frac (127349284309494399875034374321124299926225689452341492789562063038750853240472716104703073406890666181) (381642682650041225806365447573279186684752633037700187697881254731045327295049934072541458027311126895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F03LogH2 = N3.frac (14503492870033508617508114900719531263820303911670376969546528320706936865184) (72425917347147930566904558228425730842320316182012321743184686629710735313295) := rfl
  have hInt19 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72425917347147930566904558228425730842320316182012321743184686629710735313295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (381642682650041225806365447573279186684752633037700187697881254731045327295049934072541458027311126895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9312016125419442274849 : Int) * (14503492870033508617508114900719531263820303911670376969546528320706936865184 : Int) * (381642682650041225806365447573279186684752633037700187697881254731045327295049934072541458027311126895 : Int) = (135056759480657939579225130031237697974811773108096890268311461735744142122738080522587397786957216 : Int) * 5269421453383496310850081 * 72425917347147930566904558228425730842320316182012321743184686629710735313295 := rfl
  have hBridge23 : ((q11EdgeS001G032082F03LogY ^ 2) * q11EdgeS001G032082F03LogH2) = N3.frac (135056759480657939579225130031237697974811773108096890268311461735744142122738080522587397786957216) (381642682650041225806365447573279186684752633037700187697881254731045327295049934072541458027311126895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (381642682650041225806365447573279186684752633037700187697881254731045327295049934072541458027311126895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (381642682650041225806365447573279186684752633037700187697881254731045327295049934072541458027311126895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 381642682650041225806365447573279186684752633037700187697881254731045327295049934072541458027311126895 + (135056759480657939579225130031237697974811773108096890268311461735744142122738080522587397786957216 : Int) * 3) * (381642682650041225806365447573279186684752633037700187697881254731045327295049934072541458027311126895 : Int) = (127349284309494399875034374321124299926225689452341492789562063038750853240472716104703073406890666181 : Int) * 3 * 381642682650041225806365447573279186684752633037700187697881254731045327295049934072541458027311126895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082F03LogY ^ 2) * q11EdgeS001G032082F03LogH2)) = N3.frac (127349284309494399875034374321124299926225689452341492789562063038750853240472716104703073406890666181) (381642682650041225806365447573279186684752633037700187697881254731045327295049934072541458027311126895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (381642682650041225806365447573279186684752633037700187697881254731045327295049934072541458027311126895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (381642682650041225806365447573279186684752633037700187697881254731045327295049934072541458027311126895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (127349284309494399875034374321124299926225689452341492789562063038750853240472716104703073406890666181 : Int) * 381642682650041225806365447573279186684752633037700187697881254731045327295049934072541458027311126895 = (127349284309494399875034374321124299926225689452341492789562063038750853240472716104703073406890666181 : Int) * 381642682650041225806365447573279186684752633037700187697881254731045327295049934072541458027311126895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082F03LogY ^ 2) * q11EdgeS001G032082F03LogH2)) = q11EdgeS001G032082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F03LogY ^ 2) 1 4 q11EdgeS001G032082F03LogH2 q11EdgeS001G032082F03LogH1 q11EdgeS001G032082F03LogH2_exact hBridge32
theorem q11EdgeS001G032082F03LogH0_exact : hsum (q11EdgeS001G032082F03LogY ^ 2) 0 6 = q11EdgeS001G032082F03LogH0 := by
  have hBridge1 : q11EdgeS001G032082F03LogY = N3.frac (96498788207) (2295522043759) := rfl
  have hInt2 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96498788207 : Int) * (96498788207 : Int) * (5269421453383496310850081 : Int) = (9312016125419442274849 : Int) * 2295522043759 * 2295522043759 := rfl
  have hBridge6 : (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) = N3.frac (9312016125419442274849) (5269421453383496310850081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F03LogY ^ 2) = (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) := pow_two q11EdgeS001G032082F03LogY
  have hBridge8 : (q11EdgeS001G032082F03LogY ^ 2) = N3.frac (9312016125419442274849) (5269421453383496310850081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082F03LogH0 = N3.frac (2012222018072007324473443022626891960693909114956004234232166928943504422917667337306013356843059675432699022228728711223210164) (2011036139482956687457698338155031754805579441259038439166245482240094062029871103671501291015878576447932090002488927512028495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082F03LogH1 = N3.frac (127349284309494399875034374321124299926225689452341492789562063038750853240472716104703073406890666181) (381642682650041225806365447573279186684752633037700187697881254731045327295049934072541458027311126895) := rfl
  have hInt19 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (381642682650041225806365447573279186684752633037700187697881254731045327295049934072541458027311126895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2011036139482956687457698338155031754805579441259038439166245482240094062029871103671501291015878576447932090002488927512028495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9312016125419442274849 : Int) * (127349284309494399875034374321124299926225689452341492789562063038750853240472716104703073406890666181 : Int) * (2011036139482956687457698338155031754805579441259038439166245482240094062029871103671501291015878576447932090002488927512028495 : Int) = (1185878589050637015744684471860205888329673696965795065921446703410360887796233634512065827181098984766932226239783711181669 : Int) * 5269421453383496310850081 * 381642682650041225806365447573279186684752633037700187697881254731045327295049934072541458027311126895 := rfl
  have hBridge23 : ((q11EdgeS001G032082F03LogY ^ 2) * q11EdgeS001G032082F03LogH1) = N3.frac (1185878589050637015744684471860205888329673696965795065921446703410360887796233634512065827181098984766932226239783711181669) (2011036139482956687457698338155031754805579441259038439166245482240094062029871103671501291015878576447932090002488927512028495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2011036139482956687457698338155031754805579441259038439166245482240094062029871103671501291015878576447932090002488927512028495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2011036139482956687457698338155031754805579441259038439166245482240094062029871103671501291015878576447932090002488927512028495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2011036139482956687457698338155031754805579441259038439166245482240094062029871103671501291015878576447932090002488927512028495 + (1185878589050637015744684471860205888329673696965795065921446703410360887796233634512065827181098984766932226239783711181669 : Int) * 1) * (2011036139482956687457698338155031754805579441259038439166245482240094062029871103671501291015878576447932090002488927512028495 : Int) = (2012222018072007324473443022626891960693909114956004234232166928943504422917667337306013356843059675432699022228728711223210164 : Int) * 1 * 2011036139482956687457698338155031754805579441259038439166245482240094062029871103671501291015878576447932090002488927512028495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082F03LogY ^ 2) * q11EdgeS001G032082F03LogH1)) = N3.frac (2012222018072007324473443022626891960693909114956004234232166928943504422917667337306013356843059675432699022228728711223210164) (2011036139482956687457698338155031754805579441259038439166245482240094062029871103671501291015878576447932090002488927512028495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2011036139482956687457698338155031754805579441259038439166245482240094062029871103671501291015878576447932090002488927512028495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2011036139482956687457698338155031754805579441259038439166245482240094062029871103671501291015878576447932090002488927512028495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2012222018072007324473443022626891960693909114956004234232166928943504422917667337306013356843059675432699022228728711223210164 : Int) * 2011036139482956687457698338155031754805579441259038439166245482240094062029871103671501291015878576447932090002488927512028495 = (2012222018072007324473443022626891960693909114956004234232166928943504422917667337306013356843059675432699022228728711223210164 : Int) * 2011036139482956687457698338155031754805579441259038439166245482240094062029871103671501291015878576447932090002488927512028495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082F03LogY ^ 2) * q11EdgeS001G032082F03LogH1)) = q11EdgeS001G032082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082F03LogY ^ 2) 0 5 q11EdgeS001G032082F03LogH1 q11EdgeS001G032082F03LogH0 q11EdgeS001G032082F03LogH1_exact hBridge32
theorem q11EdgeS001G032082F03LogP0_exact : (q11EdgeS001G032082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G032082F03LogP0 := by
  have hBridge1 : q11EdgeS001G032082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G032082F03LogP1_exact : (q11EdgeS001G032082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G032082F03LogP1 := by
  have hBridge1 : q11EdgeS001G032082F03LogP1 = N3.frac (9312016125419442274849) (5269421453383496310850081) := rfl
  have hBridge2 : q11EdgeS001G032082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082F03LogY = N3.frac (96498788207) (2295522043759) := rfl
  have hInt4 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96498788207 : Int) * (96498788207 : Int) * (5269421453383496310850081 : Int) = (9312016125419442274849 : Int) * 2295522043759 * 2295522043759 := rfl
  have hBridge8 : (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) = N3.frac (9312016125419442274849) (5269421453383496310850081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F03LogY ^ 2) = (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) := pow_two q11EdgeS001G032082F03LogY
  have hBridge10 : (q11EdgeS001G032082F03LogY ^ 2) = N3.frac (9312016125419442274849) (5269421453383496310850081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9312016125419442274849 : Int) * (5269421453383496310850081 : Int) = (9312016125419442274849 : Int) * 1 * 5269421453383496310850081 := rfl
  have hBridge15 : (q11EdgeS001G032082F03LogP0 * (q11EdgeS001G032082F03LogY ^ 2)) = N3.frac (9312016125419442274849) (5269421453383496310850081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9312016125419442274849 : Int) * 5269421453383496310850081 = (9312016125419442274849 : Int) * 5269421453383496310850081 := rfl
  have hBridge19 : (q11EdgeS001G032082F03LogP0 * (q11EdgeS001G032082F03LogY ^ 2)) = q11EdgeS001G032082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F03LogY ^ 2) 0 q11EdgeS001G032082F03LogP0 q11EdgeS001G032082F03LogP1 q11EdgeS001G032082F03LogP0_exact hBridge19
theorem q11EdgeS001G032082F03LogP2_exact : (q11EdgeS001G032082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G032082F03LogP2 := by
  have hBridge1 : q11EdgeS001G032082F03LogP2 = N3.frac (86713644320071722078977071702180504057972801) (27766802453378238584226616396811007954124857706561) := rfl
  have hBridge2 : q11EdgeS001G032082F03LogP1 = N3.frac (9312016125419442274849) (5269421453383496310850081) := rfl
  have hBridge3 : q11EdgeS001G032082F03LogY = N3.frac (96498788207) (2295522043759) := rfl
  have hInt4 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96498788207 : Int) * (96498788207 : Int) * (5269421453383496310850081 : Int) = (9312016125419442274849 : Int) * 2295522043759 * 2295522043759 := rfl
  have hBridge8 : (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) = N3.frac (9312016125419442274849) (5269421453383496310850081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F03LogY ^ 2) = (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) := pow_two q11EdgeS001G032082F03LogY
  have hBridge10 : (q11EdgeS001G032082F03LogY ^ 2) = N3.frac (9312016125419442274849) (5269421453383496310850081) := hBridge9.trans hBridge8
  have hInt11 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27766802453378238584226616396811007954124857706561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9312016125419442274849 : Int) * (9312016125419442274849 : Int) * (27766802453378238584226616396811007954124857706561 : Int) = (86713644320071722078977071702180504057972801 : Int) * 5269421453383496310850081 * 5269421453383496310850081 := rfl
  have hBridge15 : (q11EdgeS001G032082F03LogP1 * (q11EdgeS001G032082F03LogY ^ 2)) = N3.frac (86713644320071722078977071702180504057972801) (27766802453378238584226616396811007954124857706561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27766802453378238584226616396811007954124857706561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27766802453378238584226616396811007954124857706561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86713644320071722078977071702180504057972801 : Int) * 27766802453378238584226616396811007954124857706561 = (86713644320071722078977071702180504057972801 : Int) * 27766802453378238584226616396811007954124857706561 := rfl
  have hBridge19 : (q11EdgeS001G032082F03LogP1 * (q11EdgeS001G032082F03LogY ^ 2)) = q11EdgeS001G032082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F03LogY ^ 2) 1 q11EdgeS001G032082F03LogP1 q11EdgeS001G032082F03LogP2 q11EdgeS001G032082F03LogP1_exact hBridge19
theorem q11EdgeS001G032082F03LogP3_exact : (q11EdgeS001G032082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G032082F03LogP3 := by
  have hBridge1 : q11EdgeS001G032082F03LogP3 = N3.frac (807478854202393905390010966175629094042145832979109712426808382049) (146314984539692789024049612582678244125899628650529942915524619453961081441) := rfl
  have hBridge2 : q11EdgeS001G032082F03LogP2 = N3.frac (86713644320071722078977071702180504057972801) (27766802453378238584226616396811007954124857706561) := rfl
  have hBridge3 : q11EdgeS001G032082F03LogY = N3.frac (96498788207) (2295522043759) := rfl
  have hInt4 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96498788207 : Int) * (96498788207 : Int) * (5269421453383496310850081 : Int) = (9312016125419442274849 : Int) * 2295522043759 * 2295522043759 := rfl
  have hBridge8 : (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) = N3.frac (9312016125419442274849) (5269421453383496310850081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F03LogY ^ 2) = (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) := pow_two q11EdgeS001G032082F03LogY
  have hBridge10 : (q11EdgeS001G032082F03LogY ^ 2) = N3.frac (9312016125419442274849) (5269421453383496310850081) := hBridge9.trans hBridge8
  have hInt11 : (27766802453378238584226616396811007954124857706561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146314984539692789024049612582678244125899628650529942915524619453961081441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86713644320071722078977071702180504057972801 : Int) * (9312016125419442274849 : Int) * (146314984539692789024049612582678244125899628650529942915524619453961081441 : Int) = (807478854202393905390010966175629094042145832979109712426808382049 : Int) * 27766802453378238584226616396811007954124857706561 * 5269421453383496310850081 := rfl
  have hBridge15 : (q11EdgeS001G032082F03LogP2 * (q11EdgeS001G032082F03LogY ^ 2)) = N3.frac (807478854202393905390010966175629094042145832979109712426808382049) (146314984539692789024049612582678244125899628650529942915524619453961081441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146314984539692789024049612582678244125899628650529942915524619453961081441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146314984539692789024049612582678244125899628650529942915524619453961081441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (807478854202393905390010966175629094042145832979109712426808382049 : Int) * 146314984539692789024049612582678244125899628650529942915524619453961081441 = (807478854202393905390010966175629094042145832979109712426808382049 : Int) * 146314984539692789024049612582678244125899628650529942915524619453961081441 := rfl
  have hBridge19 : (q11EdgeS001G032082F03LogP2 * (q11EdgeS001G032082F03LogY ^ 2)) = q11EdgeS001G032082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F03LogY ^ 2) 2 q11EdgeS001G032082F03LogP2 q11EdgeS001G032082F03LogP3 q11EdgeS001G032082F03LogP2_exact hBridge19
theorem q11EdgeS001G032082F03LogP4_exact : (q11EdgeS001G032082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G032082F03LogP4 := by
  have hBridge1 : q11EdgeS001G032082F03LogP4 = N3.frac (7519256111267906828092622634092647187953365687171733031128716320400499252304253655785601) (770995318484931769305788782976321589262126531389293308480568191375849146050605927419275672782446721) := rfl
  have hBridge2 : q11EdgeS001G032082F03LogP3 = N3.frac (807478854202393905390010966175629094042145832979109712426808382049) (146314984539692789024049612582678244125899628650529942915524619453961081441) := rfl
  have hBridge3 : q11EdgeS001G032082F03LogY = N3.frac (96498788207) (2295522043759) := rfl
  have hInt4 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96498788207 : Int) * (96498788207 : Int) * (5269421453383496310850081 : Int) = (9312016125419442274849 : Int) * 2295522043759 * 2295522043759 := rfl
  have hBridge8 : (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) = N3.frac (9312016125419442274849) (5269421453383496310850081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F03LogY ^ 2) = (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) := pow_two q11EdgeS001G032082F03LogY
  have hBridge10 : (q11EdgeS001G032082F03LogY ^ 2) = N3.frac (9312016125419442274849) (5269421453383496310850081) := hBridge9.trans hBridge8
  have hInt11 : (146314984539692789024049612582678244125899628650529942915524619453961081441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (770995318484931769305788782976321589262126531389293308480568191375849146050605927419275672782446721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (807478854202393905390010966175629094042145832979109712426808382049 : Int) * (9312016125419442274849 : Int) * (770995318484931769305788782976321589262126531389293308480568191375849146050605927419275672782446721 : Int) = (7519256111267906828092622634092647187953365687171733031128716320400499252304253655785601 : Int) * 146314984539692789024049612582678244125899628650529942915524619453961081441 * 5269421453383496310850081 := rfl
  have hBridge15 : (q11EdgeS001G032082F03LogP3 * (q11EdgeS001G032082F03LogY ^ 2)) = N3.frac (7519256111267906828092622634092647187953365687171733031128716320400499252304253655785601) (770995318484931769305788782976321589262126531389293308480568191375849146050605927419275672782446721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (770995318484931769305788782976321589262126531389293308480568191375849146050605927419275672782446721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (770995318484931769305788782976321589262126531389293308480568191375849146050605927419275672782446721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7519256111267906828092622634092647187953365687171733031128716320400499252304253655785601 : Int) * 770995318484931769305788782976321589262126531389293308480568191375849146050605927419275672782446721 = (7519256111267906828092622634092647187953365687171733031128716320400499252304253655785601 : Int) * 770995318484931769305788782976321589262126531389293308480568191375849146050605927419275672782446721 := rfl
  have hBridge19 : (q11EdgeS001G032082F03LogP3 * (q11EdgeS001G032082F03LogY ^ 2)) = q11EdgeS001G032082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F03LogY ^ 2) 3 q11EdgeS001G032082F03LogP3 q11EdgeS001G032082F03LogP4 q11EdgeS001G032082F03LogP3_exact hBridge19
theorem q11EdgeS001G032082F03LogP5_exact : (q11EdgeS001G032082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G032082F03LogP5 := by
  have hBridge1 : q11EdgeS001G032082F03LogP5 = N3.frac (70019434159285436466678561263872454975475973506504406202419025125626458399065631601907535813277962093658649249) (4062699271682740782742824925565720716778948366179875634679283802505240529353274956912123820234098134238246646469674601034401) := rfl
  have hBridge2 : q11EdgeS001G032082F03LogP4 = N3.frac (7519256111267906828092622634092647187953365687171733031128716320400499252304253655785601) (770995318484931769305788782976321589262126531389293308480568191375849146050605927419275672782446721) := rfl
  have hBridge3 : q11EdgeS001G032082F03LogY = N3.frac (96498788207) (2295522043759) := rfl
  have hInt4 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96498788207 : Int) * (96498788207 : Int) * (5269421453383496310850081 : Int) = (9312016125419442274849 : Int) * 2295522043759 * 2295522043759 := rfl
  have hBridge8 : (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) = N3.frac (9312016125419442274849) (5269421453383496310850081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F03LogY ^ 2) = (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) := pow_two q11EdgeS001G032082F03LogY
  have hBridge10 : (q11EdgeS001G032082F03LogY ^ 2) = N3.frac (9312016125419442274849) (5269421453383496310850081) := hBridge9.trans hBridge8
  have hInt11 : (770995318484931769305788782976321589262126531389293308480568191375849146050605927419275672782446721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4062699271682740782742824925565720716778948366179875634679283802505240529353274956912123820234098134238246646469674601034401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7519256111267906828092622634092647187953365687171733031128716320400499252304253655785601 : Int) * (9312016125419442274849 : Int) * (4062699271682740782742824925565720716778948366179875634679283802505240529353274956912123820234098134238246646469674601034401 : Int) = (70019434159285436466678561263872454975475973506504406202419025125626458399065631601907535813277962093658649249 : Int) * 770995318484931769305788782976321589262126531389293308480568191375849146050605927419275672782446721 * 5269421453383496310850081 := rfl
  have hBridge15 : (q11EdgeS001G032082F03LogP4 * (q11EdgeS001G032082F03LogY ^ 2)) = N3.frac (70019434159285436466678561263872454975475973506504406202419025125626458399065631601907535813277962093658649249) (4062699271682740782742824925565720716778948366179875634679283802505240529353274956912123820234098134238246646469674601034401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4062699271682740782742824925565720716778948366179875634679283802505240529353274956912123820234098134238246646469674601034401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4062699271682740782742824925565720716778948366179875634679283802505240529353274956912123820234098134238246646469674601034401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70019434159285436466678561263872454975475973506504406202419025125626458399065631601907535813277962093658649249 : Int) * 4062699271682740782742824925565720716778948366179875634679283802505240529353274956912123820234098134238246646469674601034401 = (70019434159285436466678561263872454975475973506504406202419025125626458399065631601907535813277962093658649249 : Int) * 4062699271682740782742824925565720716778948366179875634679283802505240529353274956912123820234098134238246646469674601034401 := rfl
  have hBridge19 : (q11EdgeS001G032082F03LogP4 * (q11EdgeS001G032082F03LogY ^ 2)) = q11EdgeS001G032082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F03LogY ^ 2) 4 q11EdgeS001G032082F03LogP4 q11EdgeS001G032082F03LogP5 q11EdgeS001G032082F03LogP4_exact hBridge19
theorem q11EdgeS001G032082F03LogP6_exact : (q11EdgeS001G032082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G032082F03LogP6 := by
  have hBridge1 : q11EdgeS001G032082F03LogP6 = N3.frac (652022099984010913602784248968880197198745819916545793774587039412198312404150496127399905427416452912565347772530114763285145438401) (21408074700850539873206695885038857911666809492452651543001685151825497821406552026547280900958241998631985791899284682462266304279655421082234636481) := rfl
  have hBridge2 : q11EdgeS001G032082F03LogP5 = N3.frac (70019434159285436466678561263872454975475973506504406202419025125626458399065631601907535813277962093658649249) (4062699271682740782742824925565720716778948366179875634679283802505240529353274956912123820234098134238246646469674601034401) := rfl
  have hBridge3 : q11EdgeS001G032082F03LogY = N3.frac (96498788207) (2295522043759) := rfl
  have hInt4 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96498788207 : Int) * (96498788207 : Int) * (5269421453383496310850081 : Int) = (9312016125419442274849 : Int) * 2295522043759 * 2295522043759 := rfl
  have hBridge8 : (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) = N3.frac (9312016125419442274849) (5269421453383496310850081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F03LogY ^ 2) = (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) := pow_two q11EdgeS001G032082F03LogY
  have hBridge10 : (q11EdgeS001G032082F03LogY ^ 2) = N3.frac (9312016125419442274849) (5269421453383496310850081) := hBridge9.trans hBridge8
  have hInt11 : (4062699271682740782742824925565720716778948366179875634679283802505240529353274956912123820234098134238246646469674601034401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21408074700850539873206695885038857911666809492452651543001685151825497821406552026547280900958241998631985791899284682462266304279655421082234636481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70019434159285436466678561263872454975475973506504406202419025125626458399065631601907535813277962093658649249 : Int) * (9312016125419442274849 : Int) * (21408074700850539873206695885038857911666809492452651543001685151825497821406552026547280900958241998631985791899284682462266304279655421082234636481 : Int) = (652022099984010913602784248968880197198745819916545793774587039412198312404150496127399905427416452912565347772530114763285145438401 : Int) * 4062699271682740782742824925565720716778948366179875634679283802505240529353274956912123820234098134238246646469674601034401 * 5269421453383496310850081 := rfl
  have hBridge15 : (q11EdgeS001G032082F03LogP5 * (q11EdgeS001G032082F03LogY ^ 2)) = N3.frac (652022099984010913602784248968880197198745819916545793774587039412198312404150496127399905427416452912565347772530114763285145438401) (21408074700850539873206695885038857911666809492452651543001685151825497821406552026547280900958241998631985791899284682462266304279655421082234636481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21408074700850539873206695885038857911666809492452651543001685151825497821406552026547280900958241998631985791899284682462266304279655421082234636481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21408074700850539873206695885038857911666809492452651543001685151825497821406552026547280900958241998631985791899284682462266304279655421082234636481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (652022099984010913602784248968880197198745819916545793774587039412198312404150496127399905427416452912565347772530114763285145438401 : Int) * 21408074700850539873206695885038857911666809492452651543001685151825497821406552026547280900958241998631985791899284682462266304279655421082234636481 = (652022099984010913602784248968880197198745819916545793774587039412198312404150496127399905427416452912565347772530114763285145438401 : Int) * 21408074700850539873206695885038857911666809492452651543001685151825497821406552026547280900958241998631985791899284682462266304279655421082234636481 := rfl
  have hBridge19 : (q11EdgeS001G032082F03LogP5 * (q11EdgeS001G032082F03LogY ^ 2)) = q11EdgeS001G032082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F03LogY ^ 2) 5 q11EdgeS001G032082F03LogP5 q11EdgeS001G032082F03LogP6 q11EdgeS001G032082F03LogP5_exact hBridge19
def q11EdgeS001G032082F03LogPositive : QI := ⟨((1951556811665 : Rat) / 549755813888), ((975778405833 : Rat) / 274877906944)⟩
theorem q11EdgeS001G032082F03LogPositive_exact : logPos q11EdgeS001G032082F03LogArgument q11EdgeS001G032082F03LogK = q11EdgeS001G032082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G032082F03LogArgument q11EdgeS001G032082F03LogK q11EdgeS001G032082F03LogDown q11EdgeS001G032082F03LogUp q11EdgeS001G032082F03LogY q11EdgeS001G032082F03LogH0 q11EdgeS001G032082F03LogP6 q11EdgeS001G032082F03LogPositive
    q11EdgeS001G032082F03LogDown_exact q11EdgeS001G032082F03LogUp_exact q11EdgeS001G032082F03LogY_exact q11EdgeS001G032082F03LogH0_exact q11EdgeS001G032082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F03LogDown = N3.frac (1196010415983) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G032082F03LogUp = N3.frac (74750650999) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G032082F03LogY = N3.frac (96498788207) (2295522043759) := rfl
  have hBridge7 : q11EdgeS001G032082F03LogH0 = N3.frac (2012222018072007324473443022626891960693909114956004234232166928943504422917667337306013356843059675432699022228728711223210164) (2011036139482956687457698338155031754805579441259038439166245482240094062029871103671501291015878576447932090002488927512028495) := rfl
  have hBridge8 : q11EdgeS001G032082F03LogP6 = N3.frac (652022099984010913602784248968880197198745819916545793774587039412198312404150496127399905427416452912565347772530114763285145438401) (21408074700850539873206695885038857911666809492452651543001685151825497821406552026547280900958241998631985791899284682462266304279655421082234636481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1196010415983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196010415982 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G032082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2295522043759 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2295522043758 rfl
  have hInt15 : (0 : Int) * 2295522043759 ≤ (96498788207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96498788207 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G032082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2011036139482956687457698338155031754805579441259038439166245482240094062029871103671501291015878576447932090002488927512028495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4616377788979126128740972291059736383180847888695181206006041221358481258803209836007341612116576615128740593891753714279179653898244912705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96498788207 : Int) * (2012222018072007324473443022626891960693909114956004234232166928943504422917667337306013356843059675432699022228728711223210164 : Int) * (4616377788979126128740972291059736383180847888695181206006041221358481258803209836007341612116576615128740593891753714279179653898244912705 : Int) = (194176986347392761279715506036554356097672504439046268722165095742788851575499737381174612869511529757442184028426077015188621518485735948 : Int) * 2295522043759 * 2011036139482956687457698338155031754805579441259038439166245482240094062029871103671501291015878576447932090002488927512028495 := rfl
  have hBridge21 : (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogH0) = N3.frac (194176986347392761279715506036554356097672504439046268722165095742788851575499737381174612869511529757442184028426077015188621518485735948) (4616377788979126128740972291059736383180847888695181206006041221358481258803209836007341612116576615128740593891753714279179653898244912705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4616377788979126128740972291059736383180847888695181206006041221358481258803209836007341612116576615128740593891753714279179653898244912705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4616377788979126128740972291059736383180847888695181206006041221358481258803209836007341612116576615128740593891753714279179653898244912705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (194176986347392761279715506036554356097672504439046268722165095742788851575499737381174612869511529757442184028426077015188621518485735948 : Int) * (4616377788979126128740972291059736383180847888695181206006041221358481258803209836007341612116576615128740593891753714279179653898244912705 : Int) = (388353972694785522559431012073108712195345008878092537444330191485577703150999474762349225739023059514884368056852154030377243036971471896 : Int) * 1 * 4616377788979126128740972291059736383180847888695181206006041221358481258803209836007341612116576615128740593891753714279179653898244912705 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogH0)) = N3.frac (388353972694785522559431012073108712195345008878092537444330191485577703150999474762349225739023059514884368056852154030377243036971471896) (4616377788979126128740972291059736383180847888695181206006041221358481258803209836007341612116576615128740593891753714279179653898244912705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21408074700850539873206695885038857911666809492452651543001685151825497821406552026547280900958241998631985791899284682462266304279655421082234636481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49142707390241773825341955263067974424520601216361812155529893173299510968722770288013177478011930534215404907129296040575944891198954380486974988341643539772079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96498788207 : Int) * (652022099984010913602784248968880197198745819916545793774587039412198312404150496127399905427416452912565347772530114763285145438401 : Int) * (49142707390241773825341955263067974424520601216361812155529893173299510968722770288013177478011930534215404907129296040575944891198954380486974988341643539772079 : Int) = (62919342532640447238131652566763528283438167562153314968470573815124886720970939713551937163432090100796831783748682757071657189209450263737007 : Int) * 2295522043759 * 21408074700850539873206695885038857911666809492452651543001685151825497821406552026547280900958241998631985791899284682462266304279655421082234636481 := rfl
  have hBridge31 : (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogP6) = N3.frac (62919342532640447238131652566763528283438167562153314968470573815124886720970939713551937163432090100796831783748682757071657189209450263737007) (49142707390241773825341955263067974424520601216361812155529893173299510968722770288013177478011930534215404907129296040575944891198954380486974988341643539772079) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2295522043759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (96498788207 : Int) * (96498788207 : Int) * (5269421453383496310850081 : Int) = (9312016125419442274849 : Int) * 2295522043759 * 2295522043759 := rfl
  have hBridge36 : (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) = N3.frac (9312016125419442274849) (5269421453383496310850081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G032082F03LogY ^ 2) = (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogY) := pow_two q11EdgeS001G032082F03LogY
  have hBridge38 : (q11EdgeS001G032082F03LogY ^ 2) = N3.frac (9312016125419442274849) (5269421453383496310850081) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5269421453383496310850081 - (9312016125419442274849 : Int) * 1) * (5269421453383496310850081 : Int) = (5260109437258076868575232 : Int) * 1 * 5269421453383496310850081 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G032082F03LogY ^ 2)) = N3.frac (5260109437258076868575232) (5269421453383496310850081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49142707390241773825341955263067974424520601216361812155529893173299510968722770288013177478011930534215404907129296040575944891198954380486974988341643539772079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5269421453383496310850081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49055863381328638928775053118689506410790372114333098299002361560660932550300529366922326726191221305089893821799005369069684826267940885487749102068757627404288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5260109437258076868575232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (62919342532640447238131652566763528283438167562153314968470573815124886720970939713551937163432090100796831783748682757071657189209450263737007 : Int) * 5269421453383496310850081 * (49055863381328638928775053118689506410790372114333098299002361560660932550300529366922326726191221305089893821799005369069684826267940885487749102068757627404288 : Int) = (62919342532640447238131652566763528283438167562153314968470573815124886720970939713551937163432090100796831783748682757071657189209450263737007 : Int) * 49142707390241773825341955263067974424520601216361812155529893173299510968722770288013177478011930534215404907129296040575944891198954380486974988341643539772079 * (5260109437258076868575232 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogP6) / ((1 : Rat) - (q11EdgeS001G032082F03LogY ^ 2))) = N3.frac (62919342532640447238131652566763528283438167562153314968470573815124886720970939713551937163432090100796831783748682757071657189209450263737007) (49055863381328638928775053118689506410790372114333098299002361560660932550300529366922326726191221305089893821799005369069684826267940885487749102068757627404288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49055863381328638928775053118689506410790372114333098299002361560660932550300529366922326726191221305089893821799005369069684826267940885487749102068757627404288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24527931690664319464387526559344753205395186057166549149501180780330466275150264683461163363095610652544946910899502684534842413133970442743874551034378813702144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (62919342532640447238131652566763528283438167562153314968470573815124886720970939713551937163432090100796831783748682757071657189209450263737007 : Int) * (24527931690664319464387526559344753205395186057166549149501180780330466275150264683461163363095610652544946910899502684534842413133970442743874551034378813702144 : Int) = (62919342532640447238131652566763528283438167562153314968470573815124886720970939713551937163432090100796831783748682757071657189209450263737007 : Int) * 1 * 49055863381328638928775053118689506410790372114333098299002361560660932550300529366922326726191221305089893821799005369069684826267940885487749102068757627404288 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogP6) / ((1 : Rat) - (q11EdgeS001G032082F03LogY ^ 2)))) = N3.frac (62919342532640447238131652566763528283438167562153314968470573815124886720970939713551937163432090100796831783748682757071657189209450263737007) (24527931690664319464387526559344753205395186057166549149501180780330466275150264683461163363095610652544946910899502684534842413133970442743874551034378813702144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G032082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G032082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G032082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G032082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((74750650999 : Int) * 1099511627776 - (1196010415983 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G032082F03LogUp - q11EdgeS001G032082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1196010415983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1196010415983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1196010415983 : Int) = (1 : Int) * 1099511627776 * (1196010415983 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G032082F03LogUp - q11EdgeS001G032082F03LogDown) / q11EdgeS001G032082F03LogDown) = N3.frac (1) (1196010415983) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4616377788979126128740972291059736383180847888695181206006041221358481258803209836007341612116576615128740593891753714279179653898244912705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24527931690664319464387526559344753205395186057166549149501180780330466275150264683461163363095610652544946910899502684534842413133970442743874551034378813702144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4047108728959612711623941882291884278890205699432480609667694828754526935399793672771091954910775757669916240298417942948248998167105123052739300920672504260853760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((388353972694785522559431012073108712195345008878092537444330191485577703150999474762349225739023059514884368056852154030377243036971471896 : Int) * 24527931690664319464387526559344753205395186057166549149501180780330466275150264683461163363095610652544946910899502684534842413133970442743874551034378813702144 - (62919342532640447238131652566763528283438167562153314968470573815124886720970939713551937163432090100796831783748682757071657189209450263737007 : Int) * 4616377788979126128740972291059736383180847888695181206006041221358481258803209836007341612116576615128740593891753714279179653898244912705) * (4047108728959612711623941882291884278890205699432480609667694828754526935399793672771091954910775757669916240298417942948248998167105123052739300920672504260853760 : Int) = (340464066128084460464585292109537578394353321829722808828442371978381815605184000285719024948919340077647640163591472966873178252485460621274605528926185725007157 : Int) * 4616377788979126128740972291059736383180847888695181206006041221358481258803209836007341612116576615128740593891753714279179653898244912705 * 24527931690664319464387526559344753205395186057166549149501180780330466275150264683461163363095610652544946910899502684534842413133970442743874551034378813702144 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogP6) / ((1 : Rat) - (q11EdgeS001G032082F03LogY ^ 2))))) = N3.frac (340464066128084460464585292109537578394353321829722808828442371978381815605184000285719024948919340077647640163591472966873178252485460621274605528926185725007157) (4047108728959612711623941882291884278890205699432480609667694828754526935399793672771091954910775757669916240298417942948248998167105123052739300920672504260853760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G032082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4047108728959612711623941882291884278890205699432480609667694828754526935399793672771091954910775757669916240298417942948248998167105123052739300920672504260853760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (77192473010246519310454213758313832834056962956094371980050942015734232624050019698545302484717860368154835515945776804890613520948507748656068819440317235200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((340464066128084460464585292109537578394353321829722808828442371978381815605184000285719024948919340077647640163591472966873178252485460621274605528926185725007157 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 4047108728959612711623941882291884278890205699432480609667694828754526935399793672771091954910775757669916240298417942948248998167105123052739300920672504260853760) * (77192473010246519310454213758313832834056962956094371980050942015734232624050019698545302484717860368154835515945776804890613520948507748656068819440317235200000000000000000000 : Int) = (274022561848022110607980491916959149389563065547812485551932252724427204424241101312844011092628781181551846035743037255833175101050674002538118630700374092141383925100785210017 : Int) * 4047108728959612711623941882291884278890205699432480609667694828754526935399793672771091954910775757669916240298417942948248998167105123052739300920672504260853760 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogP6) / ((1 : Rat) - (q11EdgeS001G032082F03LogY ^ 2))))) + ((q11EdgeS001G032082F03LogK : Rat) * L2.lo)) = N3.frac (274022561848022110607980491916959149389563065547812485551932252724427204424241101312844011092628781181551846035743037255833175101050674002538118630700374092141383925100785210017) (77192473010246519310454213758313832834056962956094371980050942015734232624050019698545302484717860368154835515945776804890613520948507748656068819440317235200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4616377788979126128740972291059736383180847888695181206006041221358481258803209836007341612116576615128740593891753714279179653898244912705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24527931690664319464387526559344753205395186057166549149501180780330466275150264683461163363095610652544946910899502684534842413133970442743874551034378813702144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4047108728959612711623941882291884278890205699432480609667694828754526935399793672771091954910775757669916240298417942948248998167105123052739300920672504260853760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((388353972694785522559431012073108712195345008878092537444330191485577703150999474762349225739023059514884368056852154030377243036971471896 : Int) * 24527931690664319464387526559344753205395186057166549149501180780330466275150264683461163363095610652544946910899502684534842413133970442743874551034378813702144 + (62919342532640447238131652566763528283438167562153314968470573815124886720970939713551937163432090100796831783748682757071657189209450263737007 : Int) * 4616377788979126128740972291059736383180847888695181206006041221358481258803209836007341612116576615128740593891753714279179653898244912705) * (4047108728959612711623941882291884278890205699432480609667694828754526935399793672771091954910775757669916240298417942948248998167105123052739300920672504260853760 : Int) = (340464066128084481227968327880885166977798668861687142363037667488975755200473359276931642869329445549786904096181206229827666889550770454921477968044772758219467 : Int) * 4616377788979126128740972291059736383180847888695181206006041221358481258803209836007341612116576615128740593891753714279179653898244912705 * 24527931690664319464387526559344753205395186057166549149501180780330466275150264683461163363095610652544946910899502684534842413133970442743874551034378813702144 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogP6) / ((1 : Rat) - (q11EdgeS001G032082F03LogY ^ 2))))) = N3.frac (340464066128084481227968327880885166977798668861687142363037667488975755200473359276931642869329445549786904096181206229827666889550770454921477968044772758219467) (4047108728959612711623941882291884278890205699432480609667694828754526935399793672771091954910775757669916240298417942948248998167105123052739300920672504260853760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4047108728959612711623941882291884278890205699432480609667694828754526935399793672771091954910775757669916240298417942948248998167105123052739300920672504260853760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1196010415983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4047108728959612711623941882291884278890205699432480609667694828754526935399793672771091954910775757669916240298417942948248998167105123052739300920672504260853760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((340464066128084481227968327880885166977798668861687142363037667488975755200473359276931642869329445549786904096181206229827666889550770454921477968044772758219467 : Int) * 1196010415983 + (1 : Int) * 4047108728959612711623941882291884278890205699432480609667694828754526935399793672771091954910775757669916240298417942948248998167105123052739300920672504260853760) * (4047108728959612711623941882291884278890205699432480609667694828754526935399793672771091954910775757669916240298417942948248998167105123052739300920672504260853760 : Int) = (340464066131468321932761268416283833498604004063503558983495728526644411981130438521524914053624196344870102202029751455288180948971033678763877679936629807082187 : Int) * 4047108728959612711623941882291884278890205699432480609667694828754526935399793672771091954910775757669916240298417942948248998167105123052739300920672504260853760 * 1196010415983 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogP6) / ((1 : Rat) - (q11EdgeS001G032082F03LogY ^ 2))))) + ((q11EdgeS001G032082F03LogUp - q11EdgeS001G032082F03LogDown) / q11EdgeS001G032082F03LogDown)) = N3.frac (340464066131468321932761268416283833498604004063503558983495728526644411981130438521524914053624196344870102202029751455288180948971033678763877679936629807082187) (4047108728959612711623941882291884278890205699432480609667694828754526935399793672771091954910775757669916240298417942948248998167105123052739300920672504260853760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G032082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4047108728959612711623941882291884278890205699432480609667694828754526935399793672771091954910775757669916240298417942948248998167105123052739300920672504260853760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (77192473010246519310454213758313832834056962956094371980050942015734232624050019698545302484717860368154835515945776804890613520948507748656068819440317235200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((340464066131468321932761268416283833498604004063503558983495728526644411981130438521524914053624196344870102202029751455288180948971033678763877679936629807082187 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 4047108728959612711623941882291884278890205699432480609667694828754526935399793672771091954910775757669916240298417942948248998167105123052739300920672504260853760) * (77192473010246519310454213758313832834056962956094371980050942015734232624050019698545302484717860368154835515945776804890613520948507748656068819440317235200000000000000000000 : Int) = (274022561848086652643815977755878680614049805500762775689213754209210853857840285585220615626428979252670733399424680880649394123762955473260899185316271646488207169283436014943 : Int) * 4047108728959612711623941882291884278890205699432480609667694828754526935399793672771091954910775757669916240298417942948248998167105123052739300920672504260853760 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogP6) / ((1 : Rat) - (q11EdgeS001G032082F03LogY ^ 2))))) + ((q11EdgeS001G032082F03LogUp - q11EdgeS001G032082F03LogDown) / q11EdgeS001G032082F03LogDown)) + ((q11EdgeS001G032082F03LogK : Rat) * L2.hi)) = N3.frac (274022561848086652643815977755878680614049805500762775689213754209210853857840285585220615626428979252670733399424680880649394123762955473260899185316271646488207169283436014943) (77192473010246519310454213758313832834056962956094371980050942015734232624050019698545302484717860368154835515945776804890613520948507748656068819440317235200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (77192473010246519310454213758313832834056962956094371980050942015734232624050019698545302484717860368154835515945776804890613520948507748656068819440317235200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3903113623330 : Int) * 77192473010246519310454213758313832834056962956094371980050942015734232624050019698545302484717860368154835515945776804890613520948507748656068819440317235200000000000000000000 ≤ (274022561848022110607980491916959149389563065547812485551932252724427204424241101312844011092628781181551846035743037255833175101050674002538118630700374092141383925100785210017 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41901358271988273390323981218847638706799220744054206097391726141476093221019341151291577521159019394268674071273502402640923179042263290428378416391431804924411121537690632192 rfl
  have hInt114 : (274022561848022110607980491916959149389563065547812485551932252724427204424241101312844011092628781181551846035743037255833175101050674002538118630700374092141383925100785210017 : Int) * 1099511627776 < ((3903113623330 : Int)+1) * 77192473010246519310454213758313832834056962956094371980050942015734232624050019698545302484717860368154835515945776804890613520948507748656068819440317235200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35291114738258245920130232539466194127257742212040165882659215874258139403030678547253724963558840973886161444672274402249690341906244458227690403048885430275588878462309367807 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogP6) / ((1 : Rat) - (q11EdgeS001G032082F03LogY ^ 2))))) + ((q11EdgeS001G032082F03LogK : Rat) * L2.lo))) = N3.frac (3903113623330) 1099511627776 := root129_rdn_cert (3903113623330 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (77192473010246519310454213758313832834056962956094371980050942015734232624050019698545302484717860368154835515945776804890613520948507748656068819440317235200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3903113623332 : Int)-1) * 77192473010246519310454213758313832834056962956094371980050942015734232624050019698545302484717860368154835515945776804890613520948507748656068819440317235200000000000000000000 < (274022561848086652643815977755878680614049805500762775689213754209210853857840285585220615626428979252670733399424680880649394123762955473260899185316271646488207169283436014943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35673604143193712974080477174807721668729420241822035185172068052121386263547924511223667363584417885715124728141732105866824039181490392337900024084164235543920304320589856767 rfl
  have hInt118 : (274022561848086652643815977755878680614049805500762775689213754209210853857840285585220615626428979252670733399424680880649394123762955473260899185316271646488207169283436014943 : Int) * 1099511627776 ≤ (3903113623332 : Int) * 77192473010246519310454213758313832834056962956094371980050942015734232624050019698545302484717860368154835515945776804890613520948507748656068819440317235200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41518868867052806336373736583506111165327542714272336794878873963612846360502095187321635121133442482439710787804044699023789481767017356318168795356152999656079695679410143232 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogP6) / ((1 : Rat) - (q11EdgeS001G032082F03LogY ^ 2))))) + ((q11EdgeS001G032082F03LogUp - q11EdgeS001G032082F03LogDown) / q11EdgeS001G032082F03LogDown)) + ((q11EdgeS001G032082F03LogK : Rat) * L2.hi))) = N3.frac (3903113623332) 1099511627776 := root129_rup_cert (3903113623332 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G032082F03LogPositive.lo = N3.frac (1951556811665) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G032082F03LogPositive.hi = N3.frac (975778405833) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3903113623330 : Int) * 549755813888 = (1951556811665 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogP6) / ((1 : Rat) - (q11EdgeS001G032082F03LogY ^ 2))))) + ((q11EdgeS001G032082F03LogK : Rat) * L2.lo))) = q11EdgeS001G032082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3903113623332 : Int) * 274877906944 = (975778405833 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G032082F03LogY * q11EdgeS001G032082F03LogP6) / ((1 : Rat) - (q11EdgeS001G032082F03LogY ^ 2))))) + ((q11EdgeS001G032082F03LogUp - q11EdgeS001G032082F03LogDown) / q11EdgeS001G032082F03LogDown)) + ((q11EdgeS001G032082F03LogK : Rat) * L2.hi))) = q11EdgeS001G032082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G032082F03LogValue : QI := ⟨((1951556811665 : Rat) / 549755813888), ((975778405833 : Rat) / 274877906944)⟩
theorem q11EdgeS001G032082F03LogValue_exact : logI q11EdgeS001G032082F03LogArgument = q11EdgeS001G032082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G032082F03LogArgument q11EdgeS001G032082F03LogK q11EdgeS001G032082F03LogPositive q11EdgeS001G032082F03LogValue q11EdgeS001G032082F03LogK_exact q11EdgeS001G032082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F03LogArgument = N3.frac (875613171752403402208898061261727445484342841) (25155165114707730163477834798061346025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25155165114707730163477834798061346025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25155165114707730163477834798061346024999999 rfl
  have hInt7 : (0 : Int) * 25155165114707730163477834798061346025000000 < (875613171752403402208898061261727445484342841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 875613171752403402208898061261727445484342840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G032082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082F03LogPositive.lo = N3.frac (1951556811665) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G032082F03LogPositive.hi = N3.frac (975778405833) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G032082F03LogValue.lo = N3.frac (1951556811665) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G032082F03LogValue.hi = N3.frac (975778405833) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1951556811665 : Int) * 549755813888 = (1951556811665 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G032082F03LogPositive.lo = q11EdgeS001G032082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (975778405833 : Int) * 274877906944 = (975778405833 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G032082F03LogPositive.hi = q11EdgeS001G032082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G032082F03AtanMagnitude : Rat := ((29583896808943277299029 : Rat) / 637354964050000000000)
def q11EdgeS001G032082F03AtanReduced : Rat := ((637354964050000000000 : Rat) / 29583896808943277299029)
def q11EdgeS001G032082F03AtanRatio : Rat := ((637354964050000000000 : Rat) / 29583896808943277299029)
def q11EdgeS001G032082F03AtanDown : Rat := ((11843929799 : Rat) / 549755813888)
def q11EdgeS001G032082F03AtanUp : Rat := ((23687859599 : Rat) / 1099511627776)
def q11EdgeS001G032082F03AtanIndex : Nat := 0
theorem q11EdgeS001G032082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G032082F03AtanArgument = q11EdgeS001G032082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G032082F03AtanArgument = N3.frac (29583896808943277299029) (637354964050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt5 : (0 : Int) * 637354964050000000000 ≤ (29583896808943277299029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29583896808943277299029 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G032082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G032082F03AtanMagnitude = N3.frac (29583896808943277299029) (637354964050000000000) := rfl
  have hInt8 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29583896808943277299029 : Int) * 637354964050000000000 = (29583896808943277299029 : Int) * 637354964050000000000 := rfl
  have hBridge11 : q11EdgeS001G032082F03AtanArgument = q11EdgeS001G032082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G032082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G032082F03AtanMagnitude = q11EdgeS001G032082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G032082F03AtanMagnitude = N3.frac (29583896808943277299029) (637354964050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt5 : (1 : Int) * 637354964050000000000 < (29583896808943277299029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28946541844893277299028 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G032082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29583896808943277299029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29583896808943277299029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 637354964050000000000 * (29583896808943277299029 : Int) = (637354964050000000000 : Int) * 1 * (29583896808943277299029 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G032082F03AtanMagnitude) = N3.frac (637354964050000000000) (29583896808943277299029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G032082F03AtanReduced = N3.frac (637354964050000000000) (29583896808943277299029) := rfl
  have hInt14 : (29583896808943277299029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29583896808943277299029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (637354964050000000000 : Int) * 29583896808943277299029 = (637354964050000000000 : Int) * 29583896808943277299029 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G032082F03AtanMagnitude) = q11EdgeS001G032082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G032082F03AtanIndex_exact : atIdx q11EdgeS001G032082F03AtanReduced = q11EdgeS001G032082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G032082F03AtanReduced = N3.frac (637354964050000000000) (29583896808943277299029) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29583896808943277299029 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29583896808943277299028 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (637354964050000000000 : Int) * 8 < (1 : Int) * 29583896808943277299029 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24485057096543277299028 rfl
  have hBridge13 : q11EdgeS001G032082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G032082F03AtanIndex]
theorem q11EdgeS001G032082F03AtanRatio_exact : (q11EdgeS001G032082F03AtanReduced - (q11EdgeS001G032082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G032082F03AtanReduced * ((q11EdgeS001G032082F03AtanIndex : Rat) / 4)) = q11EdgeS001G032082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G032082F03AtanReduced = N3.frac (637354964050000000000) (29583896808943277299029) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G032082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G032082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G032082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G032082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29583896808943277299029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29583896808943277299029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((637354964050000000000 : Int) * 1 - (0 : Int) * 29583896808943277299029) * (29583896808943277299029 : Int) = (637354964050000000000 : Int) * 29583896808943277299029 * 1 := rfl
  have hBridge16 : (q11EdgeS001G032082F03AtanReduced - ((q11EdgeS001G032082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (637354964050000000000) (29583896808943277299029) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29583896808943277299029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (637354964050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29583896808943277299029 * 1 := rfl
  have hBridge22 : (q11EdgeS001G032082F03AtanReduced * ((q11EdgeS001G032082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G032082F03AtanReduced * ((q11EdgeS001G032082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29583896808943277299029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29583896808943277299029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (637354964050000000000 : Int) * 1 * (29583896808943277299029 : Int) = (637354964050000000000 : Int) * 29583896808943277299029 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082F03AtanReduced - ((q11EdgeS001G032082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082F03AtanReduced * ((q11EdgeS001G032082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (637354964050000000000) (29583896808943277299029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G032082F03AtanRatio = N3.frac (637354964050000000000) (29583896808943277299029) := rfl
  have hInt35 : (29583896808943277299029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29583896808943277299029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (637354964050000000000 : Int) * 29583896808943277299029 = (637354964050000000000 : Int) * 29583896808943277299029 := rfl
  have hBridge38 : ((q11EdgeS001G032082F03AtanReduced - ((q11EdgeS001G032082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082F03AtanReduced * ((q11EdgeS001G032082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G032082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G032082F03AtanDown_exact : rdn q11EdgeS001G032082F03AtanRatio = q11EdgeS001G032082F03AtanDown := by
  have hBridge1 : q11EdgeS001G032082F03AtanRatio = N3.frac (637354964050000000000) (29583896808943277299029) := rfl
  have hInt2 : 0 < (29583896808943277299029 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23687859598 : Int) * 29583896808943277299029 ≤ (637354964050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21760878047420386269658 rfl
  have hInt4 : (637354964050000000000 : Int) * 1099511627776 < ((23687859598 : Int)+1) * 29583896808943277299029 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7823018761522891029370 rfl
  have hBridge5 : (rdn q11EdgeS001G032082F03AtanRatio) = N3.frac (23687859598) 1099511627776 := root129_rdn_cert (23687859598 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082F03AtanDown = N3.frac (11843929799) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23687859598 : Int) * 549755813888 = (11843929799 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G032082F03AtanRatio) = q11EdgeS001G032082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G032082F03AtanUp_exact : rup q11EdgeS001G032082F03AtanRatio = q11EdgeS001G032082F03AtanUp := by
  have hBridge1 : q11EdgeS001G032082F03AtanRatio = N3.frac (637354964050000000000) (29583896808943277299029) := rfl
  have hInt2 : 0 < (29583896808943277299029 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23687859599 : Int)-1) * 29583896808943277299029 < (637354964050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21760878047420386269657 rfl
  have hInt4 : (637354964050000000000 : Int) * 1099511627776 ≤ (23687859599 : Int) * 29583896808943277299029 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7823018761522891029371 rfl
  have hBridge5 : (rup q11EdgeS001G032082F03AtanRatio) = N3.frac (23687859599) 1099511627776 := root129_rup_cert (23687859599 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082F03AtanUp = N3.frac (23687859599) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23687859599 : Int) * 1099511627776 = (23687859599 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G032082F03AtanRatio) = q11EdgeS001G032082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G032082F03AtanH0 : Rat := ((8736437408710854357498502475084535112836297116024951747178092100744344404146443600809709617752339162810186672145249502197 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G032082F03AtanH1 : Rat := ((9634289887954235725008855554549370967323053515752418288257795397771992565923598135541147425168763 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G032082F03AtanH2 : Rat := ((19125300432933003425081901257843992598298517670254867667002580686989815317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G032082F03AtanH3 : Rat := ((9039778080391379721844517284277579051959956931039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G032082F03AtanH4 : Rat := ((3323283495882477468818375 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G032082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082F03AtanP1 : Rat := ((140278673083640180401 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G032082F03AtanP2 : Rat := ((19678106122106796039261455523511824520801 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G032082F03AtanP3 : Rat := ((2760418615608197658672287835798699462379192077049451017021201 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G032082F03AtanP4 : Rat := ((387227860552896966472003805985699432433967576335188082039280464007939173281681601 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G032082F03AtanP5 : Rat := ((54319810459377240875355759433507420207292635888266745958745266991888574670530370146310121296282502001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G032082F03AtanP6 : Rat := ((7619910933396278502566703445168039516405314075388304274614336309851522853449883519457118959298232523533385111023283482401 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G032082F03AtanH6_exact : hsum (-q11EdgeS001G032082F03AtanDown ^ 2) 6 0 = q11EdgeS001G032082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G032082F03AtanDown = N3.frac (11843929799) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11843929799 : Int) * (11843929799 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140278673083640180401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanDown) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F03AtanDown ^ 2) = (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanDown) := pow_two q11EdgeS001G032082F03AtanDown
  have hBridge8 : (q11EdgeS001G032082F03AtanDown ^ 2) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F03AtanDown ^ 2)) = N3.frac (-140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G032082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G032082F03AtanH5_exact : hsum (-q11EdgeS001G032082F03AtanDown ^ 2) 5 1 = q11EdgeS001G032082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G032082F03AtanDown = N3.frac (11843929799) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11843929799 : Int) * (11843929799 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140278673083640180401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanDown) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F03AtanDown ^ 2) = (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanDown) := pow_two q11EdgeS001G032082F03AtanDown
  have hBridge8 : (q11EdgeS001G032082F03AtanDown ^ 2) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F03AtanDown ^ 2)) = N3.frac (-140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-140278673083640180401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F03AtanDown ^ 2)) * q11EdgeS001G032082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082F03AtanDown ^ 2)) * q11EdgeS001G032082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082F03AtanDown ^ 2)) * q11EdgeS001G032082F03AtanH6)) = q11EdgeS001G032082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F03AtanDown ^ 2) 5 0 q11EdgeS001G032082F03AtanH6 q11EdgeS001G032082F03AtanH5 q11EdgeS001G032082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a6a46dec82fa7370 : q11EdgeS001G032082F03AtanH4 = N3.frac (3323283495882477468818375) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G032082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F03AtanH4_exact : hsum (-q11EdgeS001G032082F03AtanDown ^ 2) 4 2 = q11EdgeS001G032082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G032082F03AtanDown = N3.frac (11843929799) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11843929799 : Int) * (11843929799 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140278673083640180401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanDown) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F03AtanDown ^ 2) = (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanDown) := pow_two q11EdgeS001G032082F03AtanDown
  have hBridge8 : (q11EdgeS001G032082F03AtanDown ^ 2) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F03AtanDown ^ 2)) = N3.frac (-140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F03AtanH4 = N3.frac (3323283495882477468818375) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a6a46dec82fa7370
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-140278673083640180401 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-140278673083640180401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F03AtanDown ^ 2)) * q11EdgeS001G032082F03AtanH5) = N3.frac (-140278673083640180401) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-140278673083640180401 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323283495882477468818375 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082F03AtanDown ^ 2)) * q11EdgeS001G032082F03AtanH5)) = N3.frac (3323283495882477468818375) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323283495882477468818375 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323283495882477468818375 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082F03AtanDown ^ 2)) * q11EdgeS001G032082F03AtanH5)) = q11EdgeS001G032082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F03AtanDown ^ 2) 4 1 q11EdgeS001G032082F03AtanH5 q11EdgeS001G032082F03AtanH4 q11EdgeS001G032082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0d66f1ec42ce049f : q11EdgeS001G032082F03AtanH3 = N3.frac (9039778080391379721844517284277579051959956931039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G032082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F03AtanH3_exact : hsum (-q11EdgeS001G032082F03AtanDown ^ 2) 3 3 = q11EdgeS001G032082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G032082F03AtanDown = N3.frac (11843929799) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11843929799 : Int) * (11843929799 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140278673083640180401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanDown) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F03AtanDown ^ 2) = (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanDown) := pow_two q11EdgeS001G032082F03AtanDown
  have hBridge8 : (q11EdgeS001G032082F03AtanDown ^ 2) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F03AtanDown ^ 2)) = N3.frac (-140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F03AtanH3 = N3.frac (9039778080391379721844517284277579051959956931039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0d66f1ec42ce049f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F03AtanH4 = N3.frac (3323283495882477468818375) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a6a46dec82fa7370
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-140278673083640180401 : Int) * (3323283495882477468818375 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-466185799083154934397516879203161737303668375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F03AtanDown ^ 2)) * q11EdgeS001G032082F03AtanH4) = N3.frac (-466185799083154934397516879203161737303668375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-466185799083154934397516879203161737303668375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9039778080391379721844517284277579051959956931039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082F03AtanDown ^ 2)) * q11EdgeS001G032082F03AtanH4)) = N3.frac (9039778080391379721844517284277579051959956931039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9039778080391379721844517284277579051959956931039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9039778080391379721844517284277579051959956931039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082F03AtanDown ^ 2)) * q11EdgeS001G032082F03AtanH4)) = q11EdgeS001G032082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F03AtanDown ^ 2) 3 2 q11EdgeS001G032082F03AtanH4 q11EdgeS001G032082F03AtanH3 q11EdgeS001G032082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_26c8c03f8f2e6f08 : q11EdgeS001G032082F03AtanH2 = N3.frac (19125300432933003425081901257843992598298517670254867667002580686989815317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G032082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F03AtanH2_exact : hsum (-q11EdgeS001G032082F03AtanDown ^ 2) 2 4 = q11EdgeS001G032082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G032082F03AtanDown = N3.frac (11843929799) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11843929799 : Int) * (11843929799 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140278673083640180401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanDown) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F03AtanDown ^ 2) = (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanDown) := pow_two q11EdgeS001G032082F03AtanDown
  have hBridge8 : (q11EdgeS001G032082F03AtanDown ^ 2) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F03AtanDown ^ 2)) = N3.frac (-140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F03AtanH2 = N3.frac (19125300432933003425081901257843992598298517670254867667002580686989815317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_26c8c03f8f2e6f08
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F03AtanH3 = N3.frac (9039778080391379721844517284277579051959956931039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0d66f1ec42ce049f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-140278673083640180401 : Int) * (9039778080391379721844517284277579051959956931039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1268088074087878737448398477584391179191280120288772781587292276366639 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F03AtanDown ^ 2)) * q11EdgeS001G032082F03AtanH3) = N3.frac (-1268088074087878737448398477584391179191280120288772781587292276366639) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1268088074087878737448398477584391179191280120288772781587292276366639 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19125300432933003425081901257843992598298517670254867667002580686989815317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082F03AtanDown ^ 2)) * q11EdgeS001G032082F03AtanH3)) = N3.frac (19125300432933003425081901257843992598298517670254867667002580686989815317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19125300432933003425081901257843992598298517670254867667002580686989815317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19125300432933003425081901257843992598298517670254867667002580686989815317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082F03AtanDown ^ 2)) * q11EdgeS001G032082F03AtanH3)) = q11EdgeS001G032082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F03AtanDown ^ 2) 2 3 q11EdgeS001G032082F03AtanH3 q11EdgeS001G032082F03AtanH2 q11EdgeS001G032082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5015a3fb81007a76 : q11EdgeS001G032082F03AtanH1 = N3.frac (9634289887954235725008855554549370967323053515752418288257795397771992565923598135541147425168763) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G032082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F03AtanH1_exact : hsum (-q11EdgeS001G032082F03AtanDown ^ 2) 1 5 = q11EdgeS001G032082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G032082F03AtanDown = N3.frac (11843929799) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11843929799 : Int) * (11843929799 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140278673083640180401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanDown) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F03AtanDown ^ 2) = (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanDown) := pow_two q11EdgeS001G032082F03AtanDown
  have hBridge8 : (q11EdgeS001G032082F03AtanDown ^ 2) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F03AtanDown ^ 2)) = N3.frac (-140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F03AtanH1 = N3.frac (9634289887954235725008855554549370967323053515752418288257795397771992565923598135541147425168763) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5015a3fb81007a76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F03AtanH2 = N3.frac (19125300432933003425081901257843992598298517670254867667002580686989815317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_26c8c03f8f2e6f08
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-140278673083640180401 : Int) * (19125300432933003425081901257843992598298517670254867667002580686989815317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-2682871767057810796808783832787987232117278473886201151708731269662837500776221007763553002117 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F03AtanDown ^ 2)) * q11EdgeS001G032082F03AtanH2) = N3.frac (-2682871767057810796808783832787987232117278473886201151708731269662837500776221007763553002117) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-2682871767057810796808783832787987232117278473886201151708731269662837500776221007763553002117 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9634289887954235725008855554549370967323053515752418288257795397771992565923598135541147425168763 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082F03AtanDown ^ 2)) * q11EdgeS001G032082F03AtanH2)) = N3.frac (9634289887954235725008855554549370967323053515752418288257795397771992565923598135541147425168763) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9634289887954235725008855554549370967323053515752418288257795397771992565923598135541147425168763 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9634289887954235725008855554549370967323053515752418288257795397771992565923598135541147425168763 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082F03AtanDown ^ 2)) * q11EdgeS001G032082F03AtanH2)) = q11EdgeS001G032082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F03AtanDown ^ 2) 1 4 q11EdgeS001G032082F03AtanH2 q11EdgeS001G032082F03AtanH1 q11EdgeS001G032082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8222bbf2c2d4b250 : q11EdgeS001G032082F03AtanH0 = N3.frac (8736437408710854357498502475084535112836297116024951747178092100744344404146443600809709617752339162810186672145249502197) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G032082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F03AtanH0_exact : hsum (-q11EdgeS001G032082F03AtanDown ^ 2) 0 6 = q11EdgeS001G032082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G032082F03AtanDown = N3.frac (11843929799) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11843929799 : Int) * (11843929799 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140278673083640180401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanDown) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082F03AtanDown ^ 2) = (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanDown) := pow_two q11EdgeS001G032082F03AtanDown
  have hBridge8 : (q11EdgeS001G032082F03AtanDown ^ 2) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082F03AtanDown ^ 2)) = N3.frac (-140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082F03AtanH0 = N3.frac (8736437408710854357498502475084535112836297116024951747178092100744344404146443600809709617752339162810186672145249502197) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8222bbf2c2d4b250
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082F03AtanH1 = N3.frac (9634289887954235725008855554549370967323053515752418288257795397771992565923598135541147425168763) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5015a3fb81007a76
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-140278673083640180401 : Int) * (9634289887954235725008855554549370967323053515752418288257795397771992565923598135541147425168763 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1351485401585352616497457523312684578185864593465705906121444581186855900777824377518066930939729695091150985190013963 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082F03AtanDown ^ 2)) * q11EdgeS001G032082F03AtanH1) = N3.frac (-1351485401585352616497457523312684578185864593465705906121444581186855900777824377518066930939729695091150985190013963) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1351485401585352616497457523312684578185864593465705906121444581186855900777824377518066930939729695091150985190013963 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736437408710854357498502475084535112836297116024951747178092100744344404146443600809709617752339162810186672145249502197 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082F03AtanDown ^ 2)) * q11EdgeS001G032082F03AtanH1)) = N3.frac (8736437408710854357498502475084535112836297116024951747178092100744344404146443600809709617752339162810186672145249502197) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736437408710854357498502475084535112836297116024951747178092100744344404146443600809709617752339162810186672145249502197 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736437408710854357498502475084535112836297116024951747178092100744344404146443600809709617752339162810186672145249502197 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082F03AtanDown ^ 2)) * q11EdgeS001G032082F03AtanH1)) = q11EdgeS001G032082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082F03AtanDown ^ 2) 0 5 q11EdgeS001G032082F03AtanH1 q11EdgeS001G032082F03AtanH0 q11EdgeS001G032082F03AtanH1_exact hBridge33
theorem q11EdgeS001G032082F03AtanP0_exact : (q11EdgeS001G032082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G032082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G032082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_440c0964f5362206 : q11EdgeS001G032082F03AtanP1 = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G032082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F03AtanP1_exact : (q11EdgeS001G032082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G032082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G032082F03AtanP1 = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_440c0964f5362206
  have hBridge2 : q11EdgeS001G032082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082F03AtanDown = N3.frac (11843929799) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11843929799 : Int) * (11843929799 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140278673083640180401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanDown) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F03AtanDown ^ 2) = (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanDown) := pow_two q11EdgeS001G032082F03AtanDown
  have hBridge10 : (q11EdgeS001G032082F03AtanDown ^ 2) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (140278673083640180401 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140278673083640180401 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F03AtanP0 * (q11EdgeS001G032082F03AtanDown ^ 2)) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (140278673083640180401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (140278673083640180401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F03AtanP0 * (q11EdgeS001G032082F03AtanDown ^ 2)) = q11EdgeS001G032082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F03AtanDown ^ 2) 0 q11EdgeS001G032082F03AtanP0 q11EdgeS001G032082F03AtanP1 q11EdgeS001G032082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bc00fd074cde9bee : q11EdgeS001G032082F03AtanP2 = N3.frac (19678106122106796039261455523511824520801) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G032082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F03AtanP2_exact : (q11EdgeS001G032082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G032082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G032082F03AtanP2 = N3.frac (19678106122106796039261455523511824520801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bc00fd074cde9bee
  have hBridge2 : q11EdgeS001G032082F03AtanP1 = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_440c0964f5362206
  have hBridge3 : q11EdgeS001G032082F03AtanDown = N3.frac (11843929799) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11843929799 : Int) * (11843929799 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140278673083640180401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanDown) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F03AtanDown ^ 2) = (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanDown) := pow_two q11EdgeS001G032082F03AtanDown
  have hBridge10 : (q11EdgeS001G032082F03AtanDown ^ 2) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (140278673083640180401 : Int) * (140278673083640180401 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (19678106122106796039261455523511824520801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F03AtanP1 * (q11EdgeS001G032082F03AtanDown ^ 2)) = N3.frac (19678106122106796039261455523511824520801) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19678106122106796039261455523511824520801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (19678106122106796039261455523511824520801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F03AtanP1 * (q11EdgeS001G032082F03AtanDown ^ 2)) = q11EdgeS001G032082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F03AtanDown ^ 2) 1 q11EdgeS001G032082F03AtanP1 q11EdgeS001G032082F03AtanP2 q11EdgeS001G032082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_42b284cde06d9297 : q11EdgeS001G032082F03AtanP3 = N3.frac (2760418615608197658672287835798699462379192077049451017021201) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G032082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F03AtanP3_exact : (q11EdgeS001G032082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G032082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G032082F03AtanP3 = N3.frac (2760418615608197658672287835798699462379192077049451017021201) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_42b284cde06d9297
  have hBridge2 : q11EdgeS001G032082F03AtanP2 = N3.frac (19678106122106796039261455523511824520801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bc00fd074cde9bee
  have hBridge3 : q11EdgeS001G032082F03AtanDown = N3.frac (11843929799) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11843929799 : Int) * (11843929799 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140278673083640180401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanDown) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F03AtanDown ^ 2) = (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanDown) := pow_two q11EdgeS001G032082F03AtanDown
  have hBridge10 : (q11EdgeS001G032082F03AtanDown ^ 2) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19678106122106796039261455523511824520801 : Int) * (140278673083640180401 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2760418615608197658672287835798699462379192077049451017021201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F03AtanP2 * (q11EdgeS001G032082F03AtanDown ^ 2)) = N3.frac (2760418615608197658672287835798699462379192077049451017021201) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2760418615608197658672287835798699462379192077049451017021201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2760418615608197658672287835798699462379192077049451017021201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F03AtanP2 * (q11EdgeS001G032082F03AtanDown ^ 2)) = q11EdgeS001G032082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F03AtanDown ^ 2) 2 q11EdgeS001G032082F03AtanP2 q11EdgeS001G032082F03AtanP3 q11EdgeS001G032082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a1d671e3f1ed71f5 : q11EdgeS001G032082F03AtanP4 = N3.frac (387227860552896966472003805985699432433967576335188082039280464007939173281681601) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G032082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F03AtanP4_exact : (q11EdgeS001G032082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G032082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G032082F03AtanP4 = N3.frac (387227860552896966472003805985699432433967576335188082039280464007939173281681601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a1d671e3f1ed71f5
  have hBridge2 : q11EdgeS001G032082F03AtanP3 = N3.frac (2760418615608197658672287835798699462379192077049451017021201) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_42b284cde06d9297
  have hBridge3 : q11EdgeS001G032082F03AtanDown = N3.frac (11843929799) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11843929799 : Int) * (11843929799 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140278673083640180401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanDown) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F03AtanDown ^ 2) = (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanDown) := pow_two q11EdgeS001G032082F03AtanDown
  have hBridge10 : (q11EdgeS001G032082F03AtanDown ^ 2) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2760418615608197658672287835798699462379192077049451017021201 : Int) * (140278673083640180401 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (387227860552896966472003805985699432433967576335188082039280464007939173281681601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F03AtanP3 * (q11EdgeS001G032082F03AtanDown ^ 2)) = N3.frac (387227860552896966472003805985699432433967576335188082039280464007939173281681601) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (387227860552896966472003805985699432433967576335188082039280464007939173281681601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (387227860552896966472003805985699432433967576335188082039280464007939173281681601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F03AtanP3 * (q11EdgeS001G032082F03AtanDown ^ 2)) = q11EdgeS001G032082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F03AtanDown ^ 2) 3 q11EdgeS001G032082F03AtanP3 q11EdgeS001G032082F03AtanP4 q11EdgeS001G032082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4b1e9e45f1a188cc : q11EdgeS001G032082F03AtanP5 = N3.frac (54319810459377240875355759433507420207292635888266745958745266991888574670530370146310121296282502001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G032082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F03AtanP5_exact : (q11EdgeS001G032082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G032082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G032082F03AtanP5 = N3.frac (54319810459377240875355759433507420207292635888266745958745266991888574670530370146310121296282502001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4b1e9e45f1a188cc
  have hBridge2 : q11EdgeS001G032082F03AtanP4 = N3.frac (387227860552896966472003805985699432433967576335188082039280464007939173281681601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a1d671e3f1ed71f5
  have hBridge3 : q11EdgeS001G032082F03AtanDown = N3.frac (11843929799) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11843929799 : Int) * (11843929799 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140278673083640180401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanDown) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F03AtanDown ^ 2) = (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanDown) := pow_two q11EdgeS001G032082F03AtanDown
  have hBridge10 : (q11EdgeS001G032082F03AtanDown ^ 2) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (387227860552896966472003805985699432433967576335188082039280464007939173281681601 : Int) * (140278673083640180401 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (54319810459377240875355759433507420207292635888266745958745266991888574670530370146310121296282502001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F03AtanP4 * (q11EdgeS001G032082F03AtanDown ^ 2)) = N3.frac (54319810459377240875355759433507420207292635888266745958745266991888574670530370146310121296282502001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54319810459377240875355759433507420207292635888266745958745266991888574670530370146310121296282502001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (54319810459377240875355759433507420207292635888266745958745266991888574670530370146310121296282502001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F03AtanP4 * (q11EdgeS001G032082F03AtanDown ^ 2)) = q11EdgeS001G032082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F03AtanDown ^ 2) 4 q11EdgeS001G032082F03AtanP4 q11EdgeS001G032082F03AtanP5 q11EdgeS001G032082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f9dbda3800f5a7ab : q11EdgeS001G032082F03AtanP6 = N3.frac (7619910933396278502566703445168039516405314075388304274614336309851522853449883519457118959298232523533385111023283482401) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G032082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F03AtanP6_exact : (q11EdgeS001G032082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G032082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G032082F03AtanP6 = N3.frac (7619910933396278502566703445168039516405314075388304274614336309851522853449883519457118959298232523533385111023283482401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f9dbda3800f5a7ab
  have hBridge2 : q11EdgeS001G032082F03AtanP5 = N3.frac (54319810459377240875355759433507420207292635888266745958745266991888574670530370146310121296282502001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4b1e9e45f1a188cc
  have hBridge3 : q11EdgeS001G032082F03AtanDown = N3.frac (11843929799) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11843929799 : Int) * (11843929799 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (140278673083640180401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanDown) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082F03AtanDown ^ 2) = (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanDown) := pow_two q11EdgeS001G032082F03AtanDown
  have hBridge10 : (q11EdgeS001G032082F03AtanDown ^ 2) = N3.frac (140278673083640180401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54319810459377240875355759433507420207292635888266745958745266991888574670530370146310121296282502001 : Int) * (140278673083640180401 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (7619910933396278502566703445168039516405314075388304274614336309851522853449883519457118959298232523533385111023283482401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082F03AtanP5 * (q11EdgeS001G032082F03AtanDown ^ 2)) = N3.frac (7619910933396278502566703445168039516405314075388304274614336309851522853449883519457118959298232523533385111023283482401) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7619910933396278502566703445168039516405314075388304274614336309851522853449883519457118959298232523533385111023283482401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (7619910933396278502566703445168039516405314075388304274614336309851522853449883519457118959298232523533385111023283482401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082F03AtanP5 * (q11EdgeS001G032082F03AtanDown ^ 2)) = q11EdgeS001G032082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082F03AtanDown ^ 2) 5 q11EdgeS001G032082F03AtanP5 q11EdgeS001G032082F03AtanP6 q11EdgeS001G032082F03AtanP5_exact hBridge19
def q11EdgeS001G032082F03AtanSeries : QI := ⟨((31273022418515486978735452324830456714122982342471636185954345563610952617804089909532562432362285859826161446504724225557945850070575995193504257194744037 : Rat) / (3465 * 2 ^ 507)), ((31273022419835904303837873030897809894561092901805059492465768082131463716747567617729721471815999481431395355586962010587956626826768226143620702418609947 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS001G032082F03AtanShifted : QI := ⟨((31273022418515486978735452324830456714122982342471636185954345563610952617804089909532562432362285859826161446504724225557945850070575995193504257194744037 : Rat) / (3465 * 2 ^ 507)), ((31273022419835904303837873030897809894561092901805059492465768082131463716747567617729721471815999481431395355586962010587956626826768226143620702418609947 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS001G032082F03AtanPositive : QI := ⟨((42900684240739630646948458589797443237657370632038703655381285437177864850907985593808290384618682592310301263742625096698834286674659575214717217960629388651716815152017 : Rat) / (66089630126953125 * 2 ^ 507)), ((42900684240764815608884674786203575695226099270325643413423946110697487874438976664481034093159803501324323588606519804262765124067036845806837515074811314570964658756719 : Rat) / (66089630126953125 * 2 ^ 507))⟩
def q11EdgeS001G032082F03AtanValue : QI := ⟨((425856157603 : Rat) / 274877906944), ((851712315207 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_56331aced1575825 : q11EdgeS001G032082F03AtanSeries.lo = N3.frac (31273022418515486978735452324830456714122982342471636185954345563610952617804089909532562432362285859826161446504724225557945850070575995193504257194744037) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G032082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed7bad3bc88b8153 : q11EdgeS001G032082F03AtanSeries.hi = N3.frac (31273022419835904303837873030897809894561092901805059492465768082131463716747567617729721471815999481431395355586962010587956626826768226143620702418609947) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G032082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F03AtanSeries_exact : atser q11EdgeS001G032082F03AtanRatio = q11EdgeS001G032082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G032082F03AtanRatio q11EdgeS001G032082F03AtanDown q11EdgeS001G032082F03AtanUp q11EdgeS001G032082F03AtanH0 q11EdgeS001G032082F03AtanP6 q11EdgeS001G032082F03AtanSeries
    q11EdgeS001G032082F03AtanDown_exact q11EdgeS001G032082F03AtanUp_exact q11EdgeS001G032082F03AtanH0_exact q11EdgeS001G032082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F03AtanDown = N3.frac (11843929799) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G032082F03AtanUp = N3.frac (23687859599) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G032082F03AtanH0 = N3.frac (8736437408710854357498502475084535112836297116024951747178092100744344404146443600809709617752339162810186672145249502197) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8222bbf2c2d4b250
  have hBridge7 : q11EdgeS001G032082F03AtanP6 = N3.frac (7619910933396278502566703445168039516405314075388304274614336309851522853449883519457118959298232523533385111023283482401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f9dbda3800f5a7ab
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (11843929799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11843929799 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G032082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11843929799 : Int) * (8736437408710854357498502475084535112836297116024951747178092100744344404146443600809709617752339162810186672145249502197 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (103473751362128830099525512562528980466983646821305686425939719191972450768988962523502980270233829212362282506973763835360964268403 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanH0) = N3.frac (103473751362128830099525512562528980466983646821305686425939719191972450768988962523502980270233829212362282506973763835360964268403) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11843929799 : Int) * (7619910933396278502566703445168039516405314075388304274614336309851522853449883519457118959298232523533385111023283482401 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (90249690169778087232252876919421705790762448739445669494183817052858148789504585369177167544720204313508028687791590620033695967399 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanP6) = N3.frac (90249690169778087232252876919421705790762448739445669494183817052858148789504585369177167544720204313508028687791590620033695967399) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (90249690169778087232252876919421705790762448739445669494183817052858148789504585369177167544720204313508028687791590620033695967399 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6942283859213699017865605916878592753135572979957359191860293619450626829961891182244397503440015716423694514445506970771822766723 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanP6) / (13 : Rat)) = N3.frac (6942283859213699017865605916878592753135572979957359191860293619450626829961891182244397503440015716423694514445506970771822766723) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((103473751362128830099525512562528980466983646821305686425939719191972450768988962523502980270233829212362282506973763835360964268403 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (6942283859213699017865605916878592753135572979957359191860293619450626829961891182244397503440015716423694514445506970771822766723 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (31273022418515486978735452324830456714122982342471636185954345563610952617804089909532562432362285859826161446504724225557945850070575995193504257194744037 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanH0) - ((q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanP6) / (13 : Rat))) = N3.frac (31273022418515486978735452324830456714122982342471636185954345563610952617804089909532562432362285859826161446504724225557945850070575995193504257194744037) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((103473751362128830099525512562528980466983646821305686425939719191972450768988962523502980270233829212362282506973763835360964268403 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (6942283859213699017865605916878592753135572979957359191860293619450626829961891182244397503440015716423694514445506970771822766723 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (31273022418515486978783562351974807648316790991475604833733575084362057117003681744315355276293921765719115121203563534472762053055683358500952988968134427 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanH0) + ((q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanP6) / (13 : Rat))) = N3.frac (31273022418515486978783562351974807648316790991475604833733575084362057117003681744315355276293921765719115121203563534472762053055683358500952988968134427) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23687859599 : Int) * 549755813888 - (11843929799 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G032082F03AtanUp - q11EdgeS001G032082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((31273022418515486978783562351974807648316790991475604833733575084362057117003681744315355276293921765719115121203563534472762053055683358500952988968134427 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 507 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (31273022419835904303837873030897809894561092901805059492465768082131463716747567617729721471815999481431395355586962010587956626826768226143620702418609947 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanH0) + ((q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G032082F03AtanUp - q11EdgeS001G032082F03AtanDown)) = N3.frac (31273022419835904303837873030897809894561092901805059492465768082131463716747567617729721471815999481431395355586962010587956626826768226143620702418609947) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G032082F03AtanSeries.lo = N3.frac (31273022418515486978735452324830456714122982342471636185954345563610952617804089909532562432362285859826161446504724225557945850070575995193504257194744037) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56331aced1575825
  have hBridge52 : q11EdgeS001G032082F03AtanSeries.hi = N3.frac (31273022419835904303837873030897809894561092901805059492465768082131463716747567617729721471815999481431395355586962010587956626826768226143620702418609947) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ed7bad3bc88b8153
  have hInt53 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (31273022418515486978735452324830456714122982342471636185954345563610952617804089909532562432362285859826161446504724225557945850070575995193504257194744037 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (31273022418515486978735452324830456714122982342471636185954345563610952617804089909532562432362285859826161446504724225557945850070575995193504257194744037 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanH0) - ((q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanP6) / (13 : Rat))) = q11EdgeS001G032082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (31273022419835904303837873030897809894561092901805059492465768082131463716747567617729721471815999481431395355586962010587956626826768226143620702418609947 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (31273022419835904303837873030897809894561092901805059492465768082131463716747567617729721471815999481431395355586962010587956626826768226143620702418609947 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanH0) + ((q11EdgeS001G032082F03AtanDown * q11EdgeS001G032082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G032082F03AtanUp - q11EdgeS001G032082F03AtanDown)) = q11EdgeS001G032082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8d39866a71190587 : q11EdgeS001G032082F03AtanShifted.lo = N3.frac (31273022418515486978735452324830456714122982342471636185954345563610952617804089909532562432362285859826161446504724225557945850070575995193504257194744037) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G032082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ce6a13cde83515d : q11EdgeS001G032082F03AtanShifted.hi = N3.frac (31273022419835904303837873030897809894561092901805059492465768082131463716747567617729721471815999481431395355586962010587956626826768226143620702418609947) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G032082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F03AtanShifted_exact : atanS q11EdgeS001G032082F03AtanReduced = q11EdgeS001G032082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G032082F03AtanReduced q11EdgeS001G032082F03AtanRatio q11EdgeS001G032082F03AtanIndex q11EdgeS001G032082F03AtanSeries q11EdgeS001G032082F03AtanShifted
    q11EdgeS001G032082F03AtanIndex_exact q11EdgeS001G032082F03AtanRatio_exact q11EdgeS001G032082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F03AtanSeries.lo = N3.frac (31273022418515486978735452324830456714122982342471636185954345563610952617804089909532562432362285859826161446504724225557945850070575995193504257194744037) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56331aced1575825
  have hBridge5 : q11EdgeS001G032082F03AtanSeries.hi = N3.frac (31273022419835904303837873030897809894561092901805059492465768082131463716747567617729721471815999481431395355586962010587956626826768226143620702418609947) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ed7bad3bc88b8153
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (31273022418515486978735452324830456714122982342471636185954345563610952617804089909532562432362285859826161446504724225557945850070575995193504257194744037 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (31273022418515486978735452324830456714122982342471636185954345563610952617804089909532562432362285859826161446504724225557945850070575995193504257194744037 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G032082F03AtanSeries.lo) = N3.frac (31273022418515486978735452324830456714122982342471636185954345563610952617804089909532562432362285859826161446504724225557945850070575995193504257194744037) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (31273022419835904303837873030897809894561092901805059492465768082131463716747567617729721471815999481431395355586962010587956626826768226143620702418609947 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (31273022419835904303837873030897809894561092901805059492465768082131463716747567617729721471815999481431395355586962010587956626826768226143620702418609947 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G032082F03AtanSeries.hi) = N3.frac (31273022419835904303837873030897809894561092901805059492465768082131463716747567617729721471815999481431395355586962010587956626826768226143620702418609947) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G032082F03AtanShifted.lo = N3.frac (31273022418515486978735452324830456714122982342471636185954345563610952617804089909532562432362285859826161446504724225557945850070575995193504257194744037) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d39866a71190587
  have hBridge17 : q11EdgeS001G032082F03AtanShifted.hi = N3.frac (31273022419835904303837873030897809894561092901805059492465768082131463716747567617729721471815999481431395355586962010587956626826768226143620702418609947) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ce6a13cde83515d
  have hInt18 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (31273022418515486978735452324830456714122982342471636185954345563610952617804089909532562432362285859826161446504724225557945850070575995193504257194744037 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (31273022418515486978735452324830456714122982342471636185954345563610952617804089909532562432362285859826161446504724225557945850070575995193504257194744037 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G032082F03AtanSeries.lo) = q11EdgeS001G032082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (31273022419835904303837873030897809894561092901805059492465768082131463716747567617729721471815999481431395355586962010587956626826768226143620702418609947 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (31273022419835904303837873030897809894561092901805059492465768082131463716747567617729721471815999481431395355586962010587956626826768226143620702418609947 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G032082F03AtanSeries.hi) = q11EdgeS001G032082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G032082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_867da4cd069d0f4e : q11EdgeS001G032082F03AtanPositive.lo = N3.frac (42900684240739630646948458589797443237657370632038703655381285437177864850907985593808290384618682592310301263742625096698834286674659575214717217960629388651716815152017) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G032082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6daaa9189727e73 : q11EdgeS001G032082F03AtanPositive.hi = N3.frac (42900684240764815608884674786203575695226099270325643413423946110697487874438976664481034093159803501324323588606519804262765124067036845806837515074811314570964658756719) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G032082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082F03AtanPositive_exact : atanP q11EdgeS001G032082F03AtanMagnitude = q11EdgeS001G032082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G032082F03AtanMagnitude q11EdgeS001G032082F03AtanReduced q11EdgeS001G032082F03AtanShifted q11EdgeS001G032082F03AtanPositive
    q11EdgeS001G032082F03AtanReduced_exact q11EdgeS001G032082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F03AtanMagnitude = N3.frac (29583896808943277299029) (637354964050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt7 : (1 : Int) * 637354964050000000000 < (29583896808943277299029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28946541844893277299028 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G032082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G032082F03AtanShifted.lo = N3.frac (31273022418515486978735452324830456714122982342471636185954345563610952617804089909532562432362285859826161446504724225557945850070575995193504257194744037) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d39866a71190587
  have hBridge24 : q11EdgeS001G032082F03AtanShifted.hi = N3.frac (31273022419835904303837873030897809894561092901805059492465768082131463716747567617729721471815999481431395355586962010587956626826768226143620702418609947) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ce6a13cde83515d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (31273022419835904303837873030897809894561092901805059492465768082131463716747567617729721471815999481431395355586962010587956626826768226143620702418609947 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (42900684240739630646948458589797443237657370632038703655381285437177864850907985593808290384618682592310301263742625096698834286674659575214717217960629388651716815152017 : Int) * 100000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082F03AtanShifted.hi) = N3.frac (42900684240739630646948458589797443237657370632038703655381285437177864850907985593808290384618682592310301263742625096698834286674659575214717217960629388651716815152017) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (31273022418515486978735452324830456714122982342471636185954345563610952617804089909532562432362285859826161446504724225557945850070575995193504257194744037 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (42900684240764815608884674786203575695226099270325643413423946110697487874438976664481034093159803501324323588606519804262765124067036845806837515074811314570964658756719 : Int) * 200000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082F03AtanShifted.lo) = N3.frac (42900684240764815608884674786203575695226099270325643413423946110697487874438976664481034093159803501324323588606519804262765124067036845806837515074811314570964658756719) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G032082F03AtanPositive.lo = N3.frac (42900684240739630646948458589797443237657370632038703655381285437177864850907985593808290384618682592310301263742625096698834286674659575214717217960629388651716815152017) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_867da4cd069d0f4e
  have hBridge46 : q11EdgeS001G032082F03AtanPositive.hi = N3.frac (42900684240764815608884674786203575695226099270325643413423946110697487874438976664481034093159803501324323588606519804262765124067036845806837515074811314570964658756719) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a6daaa9189727e73
  have hInt47 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (42900684240739630646948458589797443237657370632038703655381285437177864850907985593808290384618682592310301263742625096698834286674659575214717217960629388651716815152017 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (42900684240739630646948458589797443237657370632038703655381285437177864850907985593808290384618682592310301263742625096698834286674659575214717217960629388651716815152017 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082F03AtanShifted.hi) = q11EdgeS001G032082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (42900684240764815608884674786203575695226099270325643413423946110697487874438976664481034093159803501324323588606519804262765124067036845806837515074811314570964658756719 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (42900684240764815608884674786203575695226099270325643413423946110697487874438976664481034093159803501324323588606519804262765124067036845806837515074811314570964658756719 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082F03AtanShifted.lo) = q11EdgeS001G032082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G032082F03AtanValue_exact : atanI q11EdgeS001G032082F03AtanArgument = q11EdgeS001G032082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G032082F03AtanArgument q11EdgeS001G032082F03AtanMagnitude q11EdgeS001G032082F03AtanPositive q11EdgeS001G032082F03AtanValue
    q11EdgeS001G032082F03AtanMagnitude_exact q11EdgeS001G032082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F03AtanArgument = N3.frac (29583896808943277299029) (637354964050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt7 : (0 : Int) * 637354964050000000000 ≤ (29583896808943277299029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29583896808943277299029 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G032082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082F03AtanPositive.lo = N3.frac (42900684240739630646948458589797443237657370632038703655381285437177864850907985593808290384618682592310301263742625096698834286674659575214717217960629388651716815152017) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_867da4cd069d0f4e
  have hBridge10 : q11EdgeS001G032082F03AtanPositive.hi = N3.frac (42900684240764815608884674786203575695226099270325643413423946110697487874438976664481034093159803501324323588606519804262765124067036845806837515074811314570964658756719) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a6daaa9189727e73
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1703424630412 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) ≤ (42900684240739630646948458589797443237657370632038703655381285437177864850907985593808290384618682592310301263742625096698834286674659575214717217960629388651716815152017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13612848322003781783417422706772775998761792871303696548960569502414499211836551721151570880077003729613961168436242262758878785903938090790695243468097364784712559624192 rfl
  have hInt13 : (42900684240739630646948458589797443237657370632038703655381285437177864850907985593808290384618682592310301263742625096698834286674659575214717217960629388651716815152017 : Int) * 1099511627776 < ((1703424630412 : Int)+1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14078310018719195705829897360384526399750572093391663547620496392246398260190297235563592376537395451362167641383083044972902937561620715190221133722302635215287440375807 rfl
  have hBridge14 : (rdn q11EdgeS001G032082F03AtanPositive.lo) = N3.frac (1703424630412) 1099511627776 := root129_rdn_cert (1703424630412 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1703424630414 : Int)-1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) < (42900684240764815608884674786203575695226099270325643413423946110697487874438976664481034093159803501324323588606519804262765124067036845806837515074811314570964658756719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13612848475246475090932122249675550077950477433745761243960713288200345037719193138547172525099082168942579923306011561402597065484582524032703568348539016168480067026943 rfl
  have hInt17 : (42900684240764815608884674786203575695226099270325643413423946110697487874438976664481034093159803501324323588606519804262765124067036845806837515074811314570964658756719 : Int) * 1099511627776 ≤ (1703424630414 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14078309865476502398315197817481752320561887530949598852620352606460552434307655818167990731515317012033548886513313746329184657980976281948212808841860983831519932973056 rfl
  have hBridge18 : (rup q11EdgeS001G032082F03AtanPositive.hi) = N3.frac (1703424630414) 1099511627776 := root129_rup_cert (1703424630414 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G032082F03AtanValue.lo = N3.frac (425856157603) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G032082F03AtanValue.hi = N3.frac (851712315207) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1703424630412 : Int) * 274877906944 = (425856157603 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G032082F03AtanPositive.lo) = q11EdgeS001G032082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1703424630414 : Int) * 549755813888 = (851712315207 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G032082F03AtanPositive.hi) = q11EdgeS001G032082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G032082F03 : EV := ⟨⟨((2621128721659 : Rat) / 549755813888), ((2621128721663 : Rat) / 549755813888)⟩, ⟨((1951556811665 : Rat) / 1099511627776), ((975778405833 : Rat) / 549755813888)⟩, ⟨((425856157603 : Rat) / 274877906944), ((851712315207 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G032082F03AtU_exact : edge q11EdgeS001G032082F03U q11EdgeS001G032082Y = q11EdgeS001G032082F03 := by
  refine q11Edge082_exact q11EdgeS001G032082F03U q11EdgeS001G032082Y q11EdgeS001G032082F03LogArgument q11EdgeS001G032082F03AtanArgument q11EdgeS001G032082F03LogValue q11EdgeS001G032082F03AtanValue q11EdgeS001G032082F03
    q11EdgeS001G032082F03LogArgument_exact q11EdgeS001G032082F03AtanArgument_exact q11EdgeS001G032082F03LogValue_exact q11EdgeS001G032082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082F03U = N3.frac (29583896808943277299029) (5015492509685138605000) := rfl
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
  have hInt18 : (0 : Int) * 5015492509685138605000 ≤ (29583896808943277299029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29583896808943277299029 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G032082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003098501937027721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003098501937027720 rfl
  have hInt22 : (0 : Int) * 1003098501937027721 ≤ (127470992810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127470992810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G032082F03LogValue.lo = N3.frac (1951556811665) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G032082F03LogValue.hi = N3.frac (975778405833) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1951556811665 : Int) * (1099511627776 : Int) = (1951556811665 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F03LogValue.lo) = N3.frac (1951556811665) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (975778405833 : Int) * (549755813888 : Int) = (975778405833 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F03LogValue.hi) = N3.frac (975778405833) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G032082F03AtanValue.lo = N3.frac (425856157603) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G032082F03AtanValue.hi = N3.frac (851712315207) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1951556811665 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (852045183889 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F03LogValue.lo) - (1 : Rat)) = N3.frac (852045183889) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5514592333422242192819727892480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29583896808943277299029 : Int) * (852045183889 : Int) * (5514592333422242192819727892480000 : Int) = (25206816796729275006021483546143781 : Int) * 5015492509685138605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F03LogValue.lo) - (1 : Rat))) = N3.frac (25206816796729275006021483546143781) (5514592333422242192819727892480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2154137630243063356570206208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (127470992810000000 : Int) * (425856157603 : Int) * (2154137630243063356570206208 : Int) = (424096150030517498706484375 : Int) * 1003098501937027721 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G032082Y * q11EdgeS001G032082F03AtanValue.lo) = N3.frac (424096150030517498706484375) (2154137630243063356570206208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5514592333422242192819727892480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2154137630243063356570206208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5514592333422242192819727892480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((25206816796729275006021483546143781 : Int) * 2154137630243063356570206208 + (424096150030517498706484375 : Int) * 5514592333422242192819727892480000) * (5514592333422242192819727892480000 : Int) = (26292502940807399802710083546143781 : Int) * 5514592333422242192819727892480000 * 2154137630243063356570206208 := rfl
  have hBridge57 : ((q11EdgeS001G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F03AtanValue.lo)) = N3.frac (26292502940807399802710083546143781) (5514592333422242192819727892480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((975778405833 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (426022591945 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F03LogValue.hi) - (1 : Rat)) = N3.frac (426022591945) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (551459233342224219281972789248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29583896808943277299029 : Int) * (426022591945 : Int) * (551459233342224219281972789248000 : Int) = (2520681679675885890283042682344281 : Int) * 5015492509685138605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F03LogValue.hi) - (1 : Rat))) = N3.frac (2520681679675885890283042682344281) (551459233342224219281972789248000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4308275260486126713140412416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (127470992810000000 : Int) * (851712315207 : Int) * (4308275260486126713140412416 : Int) = (848192300062030864544296875 : Int) * 1003098501937027721 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G032082Y * q11EdgeS001G032082F03AtanValue.hi) = N3.frac (848192300062030864544296875) (4308275260486126713140412416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (551459233342224219281972789248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4308275260486126713140412416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (551459233342224219281972789248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2520681679675885890283042682344281 : Int) * 4308275260486126713140412416 + (848192300062030864544296875 : Int) * 551459233342224219281972789248000) * (551459233342224219281972789248000 : Int) = (2629250294083825840944712682344281 : Int) * 551459233342224219281972789248000 * 4308275260486126713140412416 := rfl
  have hBridge77 : ((q11EdgeS001G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F03AtanValue.hi)) = N3.frac (2629250294083825840944712682344281) (551459233342224219281972789248000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5514592333422242192819727892480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5242257443318 : Int) * 5514592333422242192819727892480000 ≤ (26292502940807399802710083546143781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5283973697652497124845856600621056 rfl
  have hInt80 : (26292502940807399802710083546143781 : Int) * 1099511627776 < ((5242257443318 : Int)+1) * 5514592333422242192819727892480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230618635769745067973871291858943 rfl
  have hBridge81 : (rdn ((q11EdgeS001G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F03AtanValue.lo))) = N3.frac (5242257443318) 1099511627776 := root129_rdn_cert (5242257443318 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (551459233342224219281972789248000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5242257443326 : Int)-1) * 551459233342224219281972789248000 < (2629250294083825840944712682344281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61122428804269559552088584749055 rfl
  have hInt84 : (2629250294083825840944712682344281 : Int) * 1099511627776 ≤ (5242257443326 : Int) * 551459233342224219281972789248000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 490336804537954659729884204498944 rfl
  have hBridge85 : (rup ((q11EdgeS001G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F03AtanValue.hi))) = N3.frac (5242257443326) 1099511627776 := root129_rup_cert (5242257443326 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G032082F03.g.lo = N3.frac (2621128721659) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5242257443318 : Int) * 549755813888 = (2621128721659 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F03AtanValue.lo))) = q11EdgeS001G032082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G032082F03.g.hi = N3.frac (2621128721663) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5242257443326 : Int) * 549755813888 = (2621128721663 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082F03AtanValue.hi))) = q11EdgeS001G032082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G032082F03.l.lo = N3.frac (1951556811665) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1951556811665 : Int) * 1099511627776 = (1951556811665 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F03LogValue.lo) = q11EdgeS001G032082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G032082F03.l.hi = N3.frac (975778405833) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (975778405833 : Int) * 549755813888 = (975778405833 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082F03LogValue.hi) = q11EdgeS001G032082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G032082F03.a.lo = N3.frac (425856157603) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (425856157603 : Int) * 274877906944 = (425856157603 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G032082F03AtanValue.lo = q11EdgeS001G032082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G032082F03.a.hi = N3.frac (851712315207) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (851712315207 : Int) * 549755813888 = (851712315207 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G032082F03AtanValue.hi = q11EdgeS001G032082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G032082F03_exact : edge (q11EdgeS001G032082X + frequencyEdge 3) q11EdgeS001G032082Y = q11EdgeS001G032082F03 := by
  rw [q11EdgeS001G032082F03U_exact]
  exact q11EdgeS001G032082F03AtU_exact

end Li2Lean.P0.Q11Data
end
