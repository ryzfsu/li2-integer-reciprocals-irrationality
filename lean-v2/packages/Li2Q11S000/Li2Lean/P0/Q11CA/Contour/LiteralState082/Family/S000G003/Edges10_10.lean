/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G003.Coordinates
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
def q11EdgeS000G003082F01U : Rat := ((19532048635961796883021 : Rat) / 5000036031976438645000)
def q11EdgeS000G003082F01LogArgument : Rat := ((381501868694015299709462708696858911158086441 : Rat) / 25000360321062689776075068417449436025000000)
def q11EdgeS000G003082F01AtanArgument : Rat := ((19532048635961796883021 : Rat) / 30737215850000000000)
theorem q11EdgeS000G003082F01U_exact : q11EdgeS000G003082X + frequencyEdge 1 = q11EdgeS000G003082F01U := by
  have hBridge1 : q11EdgeS000G003082X = N3.frac (12031994587997138915521) (5000036031976438645000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031994587997138915521 : Int) * 2 + (3 : Int) * 5000036031976438645000) * (5000036031976438645000 : Int) = (19532048635961796883021 : Int) * 5000036031976438645000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G003082X + frequencyEdge 1) = N3.frac (19532048635961796883021) (5000036031976438645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G003082F01U = N3.frac (19532048635961796883021) (5000036031976438645000) := rfl
  have hInt9 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19532048635961796883021 : Int) * 5000036031976438645000 = (19532048635961796883021 : Int) * 5000036031976438645000 := rfl
  have hBridge12 : (q11EdgeS000G003082X + frequencyEdge 1) = q11EdgeS000G003082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G003082F01LogArgument_exact : q11EdgeS000G003082F01U ^ 2 + q11EdgeS000G003082Y ^ 2 = q11EdgeS000G003082F01LogArgument := by
  have hBridge1 : q11EdgeS000G003082F01U = N3.frac (19532048635961796883021) (5000036031976438645000) := rfl
  have hInt2 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19532048635961796883021 : Int) * (19532048635961796883021 : Int) * (25000360321062689776075068417449436025000000 : Int) = (381500923917577090218240208696858911158086441 : Int) * 5000036031976438645000 * 5000036031976438645000 := rfl
  have hBridge6 : (q11EdgeS000G003082F01U * q11EdgeS000G003082F01U) = N3.frac (381500923917577090218240208696858911158086441) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F01U ^ 2) = (q11EdgeS000G003082F01U * q11EdgeS000G003082F01U) := pow_two q11EdgeS000G003082F01U
  have hBridge8 : (q11EdgeS000G003082F01U ^ 2) = N3.frac (381500923917577090218240208696858911158086441) (25000360321062689776075068417449436025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
  have hInt10 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000014412842507591043002736697977441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6147443170000000 : Int) * (6147443170000000 : Int) * (1000014412842507591043002736697977441 : Int) = (37791057528379648900000000000000 : Int) * 1000007206395287729 * 1000007206395287729 := rfl
  have hBridge14 : (q11EdgeS000G003082Y * q11EdgeS000G003082Y) = N3.frac (37791057528379648900000000000000) (1000014412842507591043002736697977441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G003082Y ^ 2) = (q11EdgeS000G003082Y * q11EdgeS000G003082Y) := pow_two q11EdgeS000G003082Y
  have hBridge16 : (q11EdgeS000G003082Y ^ 2) = N3.frac (37791057528379648900000000000000) (1000014412842507591043002736697977441) := hBridge15.trans hBridge14
  have hInt17 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000014412842507591043002736697977441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((381500923917577090218240208696858911158086441 : Int) * 1000014412842507591043002736697977441 + (37791057528379648900000000000000 : Int) * 25000360321062689776075068417449436025000000) * (25000360321062689776075068417449436025000000 : Int) = (381501868694015299709462708696858911158086441 : Int) * 25000360321062689776075068417449436025000000 * 1000014412842507591043002736697977441 := rfl
  have hBridge21 : ((q11EdgeS000G003082F01U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = N3.frac (381501868694015299709462708696858911158086441) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G003082F01LogArgument = N3.frac (381501868694015299709462708696858911158086441) (25000360321062689776075068417449436025000000) := rfl
  have hInt23 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (381501868694015299709462708696858911158086441 : Int) * 25000360321062689776075068417449436025000000 = (381501868694015299709462708696858911158086441 : Int) * 25000360321062689776075068417449436025000000 := rfl
  have hBridge26 : ((q11EdgeS000G003082F01U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = q11EdgeS000G003082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G003082F01AtanArgument_exact : q11EdgeS000G003082F01U / q11EdgeS000G003082Y = q11EdgeS000G003082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G003082F01U = N3.frac (19532048635961796883021) (5000036031976438645000) := rfl
  have hBridge2 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6147443170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19532048635961796883021 : Int) * 1000007206395287729 * (30737215850000000000 : Int) = (19532048635961796883021 : Int) * 5000036031976438645000 * (6147443170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G003082F01U / q11EdgeS000G003082Y) = N3.frac (19532048635961796883021) (30737215850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G003082F01AtanArgument = N3.frac (19532048635961796883021) (30737215850000000000) := rfl
  have hInt10 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19532048635961796883021 : Int) * 30737215850000000000 = (19532048635961796883021 : Int) * 30737215850000000000 := rfl
  have hBridge13 : (q11EdgeS000G003082F01U / q11EdgeS000G003082Y) = q11EdgeS000G003082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G003082F01LogK : Int := 4
def q11EdgeS000G003082F01LogDown : Rat := ((524324618801 : Rat) / 549755813888)
def q11EdgeS000G003082F01LogUp : Rat := ((1048649237603 : Rat) / 1099511627776)
def q11EdgeS000G003082F01LogY : Rat := ((-25431195087 : Rat) / 1074080432689)
theorem q11EdgeS000G003082F01LogK_exact : logRed q11EdgeS000G003082F01LogArgument = q11EdgeS000G003082F01LogK := by
  have hBridge1 : q11EdgeS000G003082F01LogArgument = N3.frac (381501868694015299709462708696858911158086441) (25000360321062689776075068417449436025000000) := rfl
  have hInt2 : (25000360321062689776075068417449436025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8065658612379830466410007129352944945363161 : Int) * 381501868694015299709462708696858911158086441 + (-123080779370946564093955827376997736661483383 : Int) * 25000360321062689776075068417449436025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G003082F01LogArgument.num = (381501868694015299709462708696858911158086441 : Int) ∧ q11EdgeS000G003082F01LogArgument.den = (25000360321062689776075068417449436025000000 : Nat) := N3.canonical hInt2 (8065658612379830466410007129352944945363161) (-123080779370946564093955827376997736661483383) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 381501868694015299709462708696858911158086441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (381501868694015299709462708696858911158086441 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 381501868694015299709462708696858911158086441 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25000360321062689776075068417449436025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25000360321062689776075068417449436025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25000360321062689776075068417449436025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400005765137003036417201094679190976400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (381501868694015299709462708696858911158086441 : Int) * 1 * (400005765137003036417201094679190976400000000 : Int) = (381501868694015299709462708696858911158086441 : Int) * 25000360321062689776075068417449436025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G003082F01LogArgument / pow2z (4 : Int)) = N3.frac (381501868694015299709462708696858911158086441) (400005765137003036417201094679190976400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (400005765137003036417201094679190976400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400005765137003036417201094679190976399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (381501868694015299709462708696858911158086441 : Int) * 3 ≤ (4 : Int) * 400005765137003036417201094679190976400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 455517454465966246540416252626187172125740677 rfl
  have hBridge42 : (q11EdgeS000G003082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (400005765137003036417201094679190976400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400005765137003036417201094679190976399999999 rfl
  have hInt45 : (2 : Int) * 400005765137003036417201094679190976400000000 ≤ (381501868694015299709462708696858911158086441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344494075808039826293985936732194780674259323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G003082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G003082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G003082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 381501868694015299709462708696858911158086441 : Int) - (Nat.log2 25000360321062689776075068417449436025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G003082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G003082F01LogDown_exact : rdn (q11EdgeS000G003082F01LogArgument / pow2z q11EdgeS000G003082F01LogK) = q11EdgeS000G003082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G003082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G003082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F01LogArgument = N3.frac (381501868694015299709462708696858911158086441) (25000360321062689776075068417449436025000000) := rfl
  have hInt10 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400005765137003036417201094679190976400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381501868694015299709462708696858911158086441 : Int) * 1 * (400005765137003036417201094679190976400000000 : Int) = (381501868694015299709462708696858911158086441 : Int) * 25000360321062689776075068417449436025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F01LogArgument / pow2z q11EdgeS000G003082F01LogK) = N3.frac (381501868694015299709462708696858911158086441) (400005765137003036417201094679190976400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400005765137003036417201094679190976400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048649237602 : Int) * 400005765137003036417201094679190976400000000 ≤ (381501868694015299709462708696858911158086441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19672234942873175600016969620617416424585216 rfl
  have hInt18 : (381501868694015299709462708696858911158086441 : Int) * 1099511627776 < ((1048649237602 : Int)+1) * 400005765137003036417201094679190976400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 380333530194129860817184125058573559975414783 rfl
  have hBridge19 : (rdn (q11EdgeS000G003082F01LogArgument / pow2z q11EdgeS000G003082F01LogK)) = N3.frac (1048649237602) 1099511627776 := root129_rdn_cert (1048649237602 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082F01LogDown = N3.frac (524324618801) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048649237602 : Int) * 549755813888 = (524324618801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G003082F01LogArgument / pow2z q11EdgeS000G003082F01LogK)) = q11EdgeS000G003082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082F01LogUp_exact : rup (q11EdgeS000G003082F01LogArgument / pow2z q11EdgeS000G003082F01LogK) = q11EdgeS000G003082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G003082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G003082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F01LogArgument = N3.frac (381501868694015299709462708696858911158086441) (25000360321062689776075068417449436025000000) := rfl
  have hInt10 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400005765137003036417201094679190976400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381501868694015299709462708696858911158086441 : Int) * 1 * (400005765137003036417201094679190976400000000 : Int) = (381501868694015299709462708696858911158086441 : Int) * 25000360321062689776075068417449436025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F01LogArgument / pow2z q11EdgeS000G003082F01LogK) = N3.frac (381501868694015299709462708696858911158086441) (400005765137003036417201094679190976400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400005765137003036417201094679190976400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048649237603 : Int)-1) * 400005765137003036417201094679190976400000000 < (381501868694015299709462708696858911158086441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19672234942873175600016969620617416424585215 rfl
  have hInt18 : (381501868694015299709462708696858911158086441 : Int) * 1099511627776 ≤ (1048649237603 : Int) * 400005765137003036417201094679190976400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380333530194129860817184125058573559975414784 rfl
  have hBridge19 : (rup (q11EdgeS000G003082F01LogArgument / pow2z q11EdgeS000G003082F01LogK)) = N3.frac (1048649237603) 1099511627776 := root129_rup_cert (1048649237603 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082F01LogUp = N3.frac (1048649237603) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048649237603 : Int) * 1099511627776 = (1048649237603 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G003082F01LogArgument / pow2z q11EdgeS000G003082F01LogK)) = q11EdgeS000G003082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082F01LogY_exact : logCoordinate q11EdgeS000G003082F01LogDown = q11EdgeS000G003082F01LogY := by
  have hBridge1 : q11EdgeS000G003082F01LogDown = N3.frac (524324618801) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((524324618801 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-25431195087 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G003082F01LogDown - (1 : Rat)) = N3.frac (-25431195087) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((524324618801 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1074080432689 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G003082F01LogDown + (1 : Rat)) = N3.frac (1074080432689) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25431195087 : Int) * 549755813888 * (1074080432689 : Int) = (-25431195087 : Int) * 549755813888 * (1074080432689 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G003082F01LogDown - (1 : Rat)) / (q11EdgeS000G003082F01LogDown + (1 : Rat))) = N3.frac (-25431195087) (1074080432689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G003082F01LogDown = ((q11EdgeS000G003082F01LogDown - (1 : Rat)) / (q11EdgeS000G003082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G003082F01LogDown = N3.frac (-25431195087) (1074080432689) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G003082F01LogY = N3.frac (-25431195087) (1074080432689) := rfl
  have hInt23 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25431195087 : Int) * 1074080432689 = (-25431195087 : Int) * 1074080432689 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G003082F01LogDown = q11EdgeS000G003082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G003082F01LogH0 : Rat := ((786882620962906197131635834835103121228348111962361857672311945799967042158731588175612785083024565134303283116266878235532 : Rat) / 786735554527017919958018162588105247669699386899678794885952065238496635077201298626714398827521159672001494029251899276385)
def q11EdgeS000G003082F01LogH1 : Rat := ((682183613875854613532130708167888256049251937574685196095846266947554803510765624626385397139680289 : Rat) / 2045862408833805372828021774830056862844333647081849811927648940814804482831416014221082198639799555)
def q11EdgeS000G003082F01LogH2 : Rat := ((118272969708277958013022386233286735858681089511386785201671331103275544672 : Rat) / 591128037001171860942003713518129939351100266988772068759534290406338413985)
def q11EdgeS000G003082F01LogH3 : Rat := ((14646346855657264234345062526054806679523877536375 : Rat) / 102479723353843031897371641779011216864149442207757)
def q11EdgeS000G003082F01LogH4 : Rat := ((12695957245891261533916052 : Rat) / 114211228812653556517301379)
def q11EdgeS000G003082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082F01LogP1 : Rat := ((646745683553052937569 : Rat) / 1153648775885389459770721)
def q11EdgeS000G003082F01LogP2 : Rat := ((418279979194505688992306081007700211629761 : Rat) / 1330905498101857557108722620506639180053888859841)
def q11EdgeS000G003082F01LogP3 : Rat := ((270520771060707342894536151828455587170625002822505298075391009 : Rat) / 1535397498704342495953256398748389452860000693477330048726063091964515361)
def q11EdgeS000G003082F01LogP4 : Rat := ((174958140994956112051997100501317985688228258036483023811592815012425106555740917121 : Rat) / 1771309444877753569548070800718663950514574586218051785218743671701129422364862349974962942545281)
def q11EdgeS000G003082F01LogP5 : Rat := ((113153422490954304072965158460332663959441844344753990443006526755504710565256145429727892698059216218849 : Rat) / 2043468972797449142748099123605468175765452952986178688015459909710380870330392983446011425526028986161042841634420517601)
def q11EdgeS000G003082F01LogP6 : Rat := ((73181487575279635414067964441328519362333252883260253704523173109086379338615576665228716165997905484901848653815168238038081 : Rat) / 2357445479027551416539508350787198001348676788759658974188653354336789953540717953158756609326677892847981993342359022638806946579571583604960321)
theorem q11EdgeS000G003082F01LogH6_exact : hsum (q11EdgeS000G003082F01LogY ^ 2) 6 0 = q11EdgeS000G003082F01LogH6 := by
  have hBridge1 : q11EdgeS000G003082F01LogY = N3.frac (-25431195087) (1074080432689) := rfl
  have hInt2 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25431195087 : Int) * (-25431195087 : Int) * (1153648775885389459770721 : Int) = (646745683553052937569 : Int) * 1074080432689 * 1074080432689 := rfl
  have hBridge6 : (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) = N3.frac (646745683553052937569) (1153648775885389459770721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F01LogY ^ 2) = (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) := pow_two q11EdgeS000G003082F01LogY
  have hBridge8 : (q11EdgeS000G003082F01LogY ^ 2) = N3.frac (646745683553052937569) (1153648775885389459770721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G003082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G003082F01LogH5_exact : hsum (q11EdgeS000G003082F01LogY ^ 2) 5 1 = q11EdgeS000G003082F01LogH5 := by
  have hBridge1 : q11EdgeS000G003082F01LogY = N3.frac (-25431195087) (1074080432689) := rfl
  have hInt2 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25431195087 : Int) * (-25431195087 : Int) * (1153648775885389459770721 : Int) = (646745683553052937569 : Int) * 1074080432689 * 1074080432689 := rfl
  have hBridge6 : (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) = N3.frac (646745683553052937569) (1153648775885389459770721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F01LogY ^ 2) = (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) := pow_two q11EdgeS000G003082F01LogY
  have hBridge8 : (q11EdgeS000G003082F01LogY ^ 2) = N3.frac (646745683553052937569) (1153648775885389459770721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (646745683553052937569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1153648775885389459770721 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G003082F01LogY ^ 2) * q11EdgeS000G003082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082F01LogY ^ 2) * q11EdgeS000G003082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082F01LogY ^ 2) * q11EdgeS000G003082F01LogH6)) = q11EdgeS000G003082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F01LogY ^ 2) 5 0 q11EdgeS000G003082F01LogH6 q11EdgeS000G003082F01LogH5 q11EdgeS000G003082F01LogH6_exact hBridge32
theorem q11EdgeS000G003082F01LogH4_exact : hsum (q11EdgeS000G003082F01LogY ^ 2) 4 2 = q11EdgeS000G003082F01LogH4 := by
  have hBridge1 : q11EdgeS000G003082F01LogY = N3.frac (-25431195087) (1074080432689) := rfl
  have hInt2 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25431195087 : Int) * (-25431195087 : Int) * (1153648775885389459770721 : Int) = (646745683553052937569 : Int) * 1074080432689 * 1074080432689 := rfl
  have hBridge6 : (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) = N3.frac (646745683553052937569) (1153648775885389459770721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F01LogY ^ 2) = (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) := pow_two q11EdgeS000G003082F01LogY
  have hBridge8 : (q11EdgeS000G003082F01LogY ^ 2) = N3.frac (646745683553052937569) (1153648775885389459770721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F01LogH4 = N3.frac (12695957245891261533916052) (114211228812653556517301379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12690136534739284057477931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (646745683553052937569 : Int) * (1 : Int) * (12690136534739284057477931 : Int) = (646745683553052937569 : Int) * 1153648775885389459770721 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G003082F01LogY ^ 2) * q11EdgeS000G003082F01LogH5) = N3.frac (646745683553052937569) (12690136534739284057477931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12690136534739284057477931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114211228812653556517301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12690136534739284057477931 + (646745683553052937569 : Int) * 9) * (114211228812653556517301379 : Int) = (12695957245891261533916052 : Int) * 9 * 12690136534739284057477931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082F01LogY ^ 2) * q11EdgeS000G003082F01LogH5)) = N3.frac (12695957245891261533916052) (114211228812653556517301379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114211228812653556517301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114211228812653556517301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12695957245891261533916052 : Int) * 114211228812653556517301379 = (12695957245891261533916052 : Int) * 114211228812653556517301379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082F01LogY ^ 2) * q11EdgeS000G003082F01LogH5)) = q11EdgeS000G003082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F01LogY ^ 2) 4 1 q11EdgeS000G003082F01LogH5 q11EdgeS000G003082F01LogH4 q11EdgeS000G003082F01LogH5_exact hBridge32
theorem q11EdgeS000G003082F01LogH3_exact : hsum (q11EdgeS000G003082F01LogY ^ 2) 3 3 = q11EdgeS000G003082F01LogH3 := by
  have hBridge1 : q11EdgeS000G003082F01LogY = N3.frac (-25431195087) (1074080432689) := rfl
  have hInt2 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25431195087 : Int) * (-25431195087 : Int) * (1153648775885389459770721 : Int) = (646745683553052937569 : Int) * 1074080432689 * 1074080432689 := rfl
  have hBridge6 : (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) = N3.frac (646745683553052937569) (1153648775885389459770721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F01LogY ^ 2) = (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) := pow_two q11EdgeS000G003082F01LogY
  have hBridge8 : (q11EdgeS000G003082F01LogY ^ 2) = N3.frac (646745683553052937569) (1153648775885389459770721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F01LogH3 = N3.frac (14646346855657264234345062526054806679523877536375) (102479723353843031897371641779011216864149442207757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F01LogH4 = N3.frac (12695957245891261533916052) (114211228812653556517301379) := rfl
  have hInt19 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (114211228812653556517301379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14639960479120433128195948825573030980592777458251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (646745683553052937569 : Int) * (12695957245891261533916052 : Int) * (14639960479120433128195948825573030980592777458251 : Int) = (912339505261586592730528640253671275871439732 : Int) * 1153648775885389459770721 * 114211228812653556517301379 := rfl
  have hBridge23 : ((q11EdgeS000G003082F01LogY ^ 2) * q11EdgeS000G003082F01LogH4) = N3.frac (912339505261586592730528640253671275871439732) (14639960479120433128195948825573030980592777458251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14639960479120433128195948825573030980592777458251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (102479723353843031897371641779011216864149442207757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14639960479120433128195948825573030980592777458251 + (912339505261586592730528640253671275871439732 : Int) * 7) * (102479723353843031897371641779011216864149442207757 : Int) = (14646346855657264234345062526054806679523877536375 : Int) * 7 * 14639960479120433128195948825573030980592777458251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082F01LogY ^ 2) * q11EdgeS000G003082F01LogH4)) = N3.frac (14646346855657264234345062526054806679523877536375) (102479723353843031897371641779011216864149442207757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102479723353843031897371641779011216864149442207757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (102479723353843031897371641779011216864149442207757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14646346855657264234345062526054806679523877536375 : Int) * 102479723353843031897371641779011216864149442207757 = (14646346855657264234345062526054806679523877536375 : Int) * 102479723353843031897371641779011216864149442207757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082F01LogY ^ 2) * q11EdgeS000G003082F01LogH4)) = q11EdgeS000G003082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F01LogY ^ 2) 3 2 q11EdgeS000G003082F01LogH4 q11EdgeS000G003082F01LogH3 q11EdgeS000G003082F01LogH4_exact hBridge32
theorem q11EdgeS000G003082F01LogH2_exact : hsum (q11EdgeS000G003082F01LogY ^ 2) 2 4 = q11EdgeS000G003082F01LogH2 := by
  have hBridge1 : q11EdgeS000G003082F01LogY = N3.frac (-25431195087) (1074080432689) := rfl
  have hInt2 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25431195087 : Int) * (-25431195087 : Int) * (1153648775885389459770721 : Int) = (646745683553052937569 : Int) * 1074080432689 * 1074080432689 := rfl
  have hBridge6 : (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) = N3.frac (646745683553052937569) (1153648775885389459770721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F01LogY ^ 2) = (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) := pow_two q11EdgeS000G003082F01LogY
  have hBridge8 : (q11EdgeS000G003082F01LogY ^ 2) = N3.frac (646745683553052937569) (1153648775885389459770721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F01LogH2 = N3.frac (118272969708277958013022386233286735858681089511386785201671331103275544672) (591128037001171860942003713518129939351100266988772068759534290406338413985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F01LogH3 = N3.frac (14646346855657264234345062526054806679523877536375) (102479723353843031897371641779011216864149442207757) := rfl
  have hInt19 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (102479723353843031897371641779011216864149442207757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118225607400234372188400742703625987870220053397754413751906858081267682797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (646745683553052937569 : Int) * (14646346855657264234345062526054806679523877536375 : Int) * (118225607400234372188400742703625987870220053397754413751906858081267682797 : Int) = (9472461608717164924328705932149597692207222726474289952894604401572375 : Int) * 1153648775885389459770721 * 102479723353843031897371641779011216864149442207757 := rfl
  have hBridge23 : ((q11EdgeS000G003082F01LogY ^ 2) * q11EdgeS000G003082F01LogH3) = N3.frac (9472461608717164924328705932149597692207222726474289952894604401572375) (118225607400234372188400742703625987870220053397754413751906858081267682797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118225607400234372188400742703625987870220053397754413751906858081267682797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (591128037001171860942003713518129939351100266988772068759534290406338413985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 118225607400234372188400742703625987870220053397754413751906858081267682797 + (9472461608717164924328705932149597692207222726474289952894604401572375 : Int) * 5) * (591128037001171860942003713518129939351100266988772068759534290406338413985 : Int) = (118272969708277958013022386233286735858681089511386785201671331103275544672 : Int) * 5 * 118225607400234372188400742703625987870220053397754413751906858081267682797 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082F01LogY ^ 2) * q11EdgeS000G003082F01LogH3)) = N3.frac (118272969708277958013022386233286735858681089511386785201671331103275544672) (591128037001171860942003713518129939351100266988772068759534290406338413985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (591128037001171860942003713518129939351100266988772068759534290406338413985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (591128037001171860942003713518129939351100266988772068759534290406338413985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118272969708277958013022386233286735858681089511386785201671331103275544672 : Int) * 591128037001171860942003713518129939351100266988772068759534290406338413985 = (118272969708277958013022386233286735858681089511386785201671331103275544672 : Int) * 591128037001171860942003713518129939351100266988772068759534290406338413985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082F01LogY ^ 2) * q11EdgeS000G003082F01LogH3)) = q11EdgeS000G003082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F01LogY ^ 2) 2 3 q11EdgeS000G003082F01LogH3 q11EdgeS000G003082F01LogH2 q11EdgeS000G003082F01LogH3_exact hBridge32
theorem q11EdgeS000G003082F01LogH1_exact : hsum (q11EdgeS000G003082F01LogY ^ 2) 1 5 = q11EdgeS000G003082F01LogH1 := by
  have hBridge1 : q11EdgeS000G003082F01LogY = N3.frac (-25431195087) (1074080432689) := rfl
  have hInt2 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25431195087 : Int) * (-25431195087 : Int) * (1153648775885389459770721 : Int) = (646745683553052937569 : Int) * 1074080432689 * 1074080432689 := rfl
  have hBridge6 : (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) = N3.frac (646745683553052937569) (1153648775885389459770721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F01LogY ^ 2) = (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) := pow_two q11EdgeS000G003082F01LogY
  have hBridge8 : (q11EdgeS000G003082F01LogY ^ 2) = N3.frac (646745683553052937569) (1153648775885389459770721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F01LogH1 = N3.frac (682183613875854613532130708167888256049251937574685196095846266947554803510765624626385397139680289) (2045862408833805372828021774830056862844333647081849811927648940814804482831416014221082198639799555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F01LogH2 = N3.frac (118272969708277958013022386233286735858681089511386785201671331103275544672) (591128037001171860942003713518129939351100266988772068759534290406338413985) := rfl
  have hInt19 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (591128037001171860942003713518129939351100266988772068759534290406338413985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (681954136277935124276007258276685620948111215693949937309216313604934827610472004740360732879933185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (646745683553052937569 : Int) * (118272969708277958013022386233286735858681089511386785201671331103275544672 : Int) * (681954136277935124276007258276685620948111215693949937309216313604934827610472004740360732879933185 : Int) = (76492532639829752041149963734211700380240626911752928876651114206658633431206628674888086582368 : Int) * 1153648775885389459770721 * 591128037001171860942003713518129939351100266988772068759534290406338413985 := rfl
  have hBridge23 : ((q11EdgeS000G003082F01LogY ^ 2) * q11EdgeS000G003082F01LogH2) = N3.frac (76492532639829752041149963734211700380240626911752928876651114206658633431206628674888086582368) (681954136277935124276007258276685620948111215693949937309216313604934827610472004740360732879933185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (681954136277935124276007258276685620948111215693949937309216313604934827610472004740360732879933185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2045862408833805372828021774830056862844333647081849811927648940814804482831416014221082198639799555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 681954136277935124276007258276685620948111215693949937309216313604934827610472004740360732879933185 + (76492532639829752041149963734211700380240626911752928876651114206658633431206628674888086582368 : Int) * 3) * (2045862408833805372828021774830056862844333647081849811927648940814804482831416014221082198639799555 : Int) = (682183613875854613532130708167888256049251937574685196095846266947554803510765624626385397139680289 : Int) * 3 * 681954136277935124276007258276685620948111215693949937309216313604934827610472004740360732879933185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082F01LogY ^ 2) * q11EdgeS000G003082F01LogH2)) = N3.frac (682183613875854613532130708167888256049251937574685196095846266947554803510765624626385397139680289) (2045862408833805372828021774830056862844333647081849811927648940814804482831416014221082198639799555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2045862408833805372828021774830056862844333647081849811927648940814804482831416014221082198639799555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2045862408833805372828021774830056862844333647081849811927648940814804482831416014221082198639799555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (682183613875854613532130708167888256049251937574685196095846266947554803510765624626385397139680289 : Int) * 2045862408833805372828021774830056862844333647081849811927648940814804482831416014221082198639799555 = (682183613875854613532130708167888256049251937574685196095846266947554803510765624626385397139680289 : Int) * 2045862408833805372828021774830056862844333647081849811927648940814804482831416014221082198639799555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082F01LogY ^ 2) * q11EdgeS000G003082F01LogH2)) = q11EdgeS000G003082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F01LogY ^ 2) 1 4 q11EdgeS000G003082F01LogH2 q11EdgeS000G003082F01LogH1 q11EdgeS000G003082F01LogH2_exact hBridge32
theorem q11EdgeS000G003082F01LogH0_exact : hsum (q11EdgeS000G003082F01LogY ^ 2) 0 6 = q11EdgeS000G003082F01LogH0 := by
  have hBridge1 : q11EdgeS000G003082F01LogY = N3.frac (-25431195087) (1074080432689) := rfl
  have hInt2 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25431195087 : Int) * (-25431195087 : Int) * (1153648775885389459770721 : Int) = (646745683553052937569 : Int) * 1074080432689 * 1074080432689 := rfl
  have hBridge6 : (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) = N3.frac (646745683553052937569) (1153648775885389459770721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F01LogY ^ 2) = (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) := pow_two q11EdgeS000G003082F01LogY
  have hBridge8 : (q11EdgeS000G003082F01LogY ^ 2) = N3.frac (646745683553052937569) (1153648775885389459770721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F01LogH0 = N3.frac (786882620962906197131635834835103121228348111962361857672311945799967042158731588175612785083024565134303283116266878235532) (786735554527017919958018162588105247669699386899678794885952065238496635077201298626714398827521159672001494029251899276385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F01LogH1 = N3.frac (682183613875854613532130708167888256049251937574685196095846266947554803510765624626385397139680289) (2045862408833805372828021774830056862844333647081849811927648940814804482831416014221082198639799555) := rfl
  have hInt19 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2045862408833805372828021774830056862844333647081849811927648940814804482831416014221082198639799555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (786735554527017919958018162588105247669699386899678794885952065238496635077201298626714398827521159672001494029251899276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (646745683553052937569 : Int) * (682183613875854613532130708167888256049251937574685196095846266947554803510765624626385397139680289 : Int) * (786735554527017919958018162588105247669699386899678794885952065238496635077201298626714398827521159672001494029251899276385 : Int) = (147066435888277173617672246997873558648725062683062786359880561470407081530289548898386255503405462301789087014978959147 : Int) * 1153648775885389459770721 * 2045862408833805372828021774830056862844333647081849811927648940814804482831416014221082198639799555 := rfl
  have hBridge23 : ((q11EdgeS000G003082F01LogY ^ 2) * q11EdgeS000G003082F01LogH1) = N3.frac (147066435888277173617672246997873558648725062683062786359880561470407081530289548898386255503405462301789087014978959147) (786735554527017919958018162588105247669699386899678794885952065238496635077201298626714398827521159672001494029251899276385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (786735554527017919958018162588105247669699386899678794885952065238496635077201298626714398827521159672001494029251899276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (786735554527017919958018162588105247669699386899678794885952065238496635077201298626714398827521159672001494029251899276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 786735554527017919958018162588105247669699386899678794885952065238496635077201298626714398827521159672001494029251899276385 + (147066435888277173617672246997873558648725062683062786359880561470407081530289548898386255503405462301789087014978959147 : Int) * 1) * (786735554527017919958018162588105247669699386899678794885952065238496635077201298626714398827521159672001494029251899276385 : Int) = (786882620962906197131635834835103121228348111962361857672311945799967042158731588175612785083024565134303283116266878235532 : Int) * 1 * 786735554527017919958018162588105247669699386899678794885952065238496635077201298626714398827521159672001494029251899276385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082F01LogY ^ 2) * q11EdgeS000G003082F01LogH1)) = N3.frac (786882620962906197131635834835103121228348111962361857672311945799967042158731588175612785083024565134303283116266878235532) (786735554527017919958018162588105247669699386899678794885952065238496635077201298626714398827521159672001494029251899276385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (786735554527017919958018162588105247669699386899678794885952065238496635077201298626714398827521159672001494029251899276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (786735554527017919958018162588105247669699386899678794885952065238496635077201298626714398827521159672001494029251899276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (786882620962906197131635834835103121228348111962361857672311945799967042158731588175612785083024565134303283116266878235532 : Int) * 786735554527017919958018162588105247669699386899678794885952065238496635077201298626714398827521159672001494029251899276385 = (786882620962906197131635834835103121228348111962361857672311945799967042158731588175612785083024565134303283116266878235532 : Int) * 786735554527017919958018162588105247669699386899678794885952065238496635077201298626714398827521159672001494029251899276385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082F01LogY ^ 2) * q11EdgeS000G003082F01LogH1)) = q11EdgeS000G003082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F01LogY ^ 2) 0 5 q11EdgeS000G003082F01LogH1 q11EdgeS000G003082F01LogH0 q11EdgeS000G003082F01LogH1_exact hBridge32
theorem q11EdgeS000G003082F01LogP0_exact : (q11EdgeS000G003082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G003082F01LogP0 := by
  have hBridge1 : q11EdgeS000G003082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G003082F01LogP1_exact : (q11EdgeS000G003082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G003082F01LogP1 := by
  have hBridge1 : q11EdgeS000G003082F01LogP1 = N3.frac (646745683553052937569) (1153648775885389459770721) := rfl
  have hBridge2 : q11EdgeS000G003082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082F01LogY = N3.frac (-25431195087) (1074080432689) := rfl
  have hInt4 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25431195087 : Int) * (-25431195087 : Int) * (1153648775885389459770721 : Int) = (646745683553052937569 : Int) * 1074080432689 * 1074080432689 := rfl
  have hBridge8 : (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) = N3.frac (646745683553052937569) (1153648775885389459770721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F01LogY ^ 2) = (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) := pow_two q11EdgeS000G003082F01LogY
  have hBridge10 : (q11EdgeS000G003082F01LogY ^ 2) = N3.frac (646745683553052937569) (1153648775885389459770721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (646745683553052937569 : Int) * (1153648775885389459770721 : Int) = (646745683553052937569 : Int) * 1 * 1153648775885389459770721 := rfl
  have hBridge15 : (q11EdgeS000G003082F01LogP0 * (q11EdgeS000G003082F01LogY ^ 2)) = N3.frac (646745683553052937569) (1153648775885389459770721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (646745683553052937569 : Int) * 1153648775885389459770721 = (646745683553052937569 : Int) * 1153648775885389459770721 := rfl
  have hBridge19 : (q11EdgeS000G003082F01LogP0 * (q11EdgeS000G003082F01LogY ^ 2)) = q11EdgeS000G003082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F01LogY ^ 2) 0 q11EdgeS000G003082F01LogP0 q11EdgeS000G003082F01LogP1 q11EdgeS000G003082F01LogP0_exact hBridge19
theorem q11EdgeS000G003082F01LogP2_exact : (q11EdgeS000G003082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G003082F01LogP2 := by
  have hBridge1 : q11EdgeS000G003082F01LogP2 = N3.frac (418279979194505688992306081007700211629761) (1330905498101857557108722620506639180053888859841) := rfl
  have hBridge2 : q11EdgeS000G003082F01LogP1 = N3.frac (646745683553052937569) (1153648775885389459770721) := rfl
  have hBridge3 : q11EdgeS000G003082F01LogY = N3.frac (-25431195087) (1074080432689) := rfl
  have hInt4 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25431195087 : Int) * (-25431195087 : Int) * (1153648775885389459770721 : Int) = (646745683553052937569 : Int) * 1074080432689 * 1074080432689 := rfl
  have hBridge8 : (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) = N3.frac (646745683553052937569) (1153648775885389459770721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F01LogY ^ 2) = (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) := pow_two q11EdgeS000G003082F01LogY
  have hBridge10 : (q11EdgeS000G003082F01LogY ^ 2) = N3.frac (646745683553052937569) (1153648775885389459770721) := hBridge9.trans hBridge8
  have hInt11 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1330905498101857557108722620506639180053888859841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (646745683553052937569 : Int) * (646745683553052937569 : Int) * (1330905498101857557108722620506639180053888859841 : Int) = (418279979194505688992306081007700211629761 : Int) * 1153648775885389459770721 * 1153648775885389459770721 := rfl
  have hBridge15 : (q11EdgeS000G003082F01LogP1 * (q11EdgeS000G003082F01LogY ^ 2)) = N3.frac (418279979194505688992306081007700211629761) (1330905498101857557108722620506639180053888859841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1330905498101857557108722620506639180053888859841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1330905498101857557108722620506639180053888859841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (418279979194505688992306081007700211629761 : Int) * 1330905498101857557108722620506639180053888859841 = (418279979194505688992306081007700211629761 : Int) * 1330905498101857557108722620506639180053888859841 := rfl
  have hBridge19 : (q11EdgeS000G003082F01LogP1 * (q11EdgeS000G003082F01LogY ^ 2)) = q11EdgeS000G003082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F01LogY ^ 2) 1 q11EdgeS000G003082F01LogP1 q11EdgeS000G003082F01LogP2 q11EdgeS000G003082F01LogP1_exact hBridge19
theorem q11EdgeS000G003082F01LogP3_exact : (q11EdgeS000G003082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G003082F01LogP3 := by
  have hBridge1 : q11EdgeS000G003082F01LogP3 = N3.frac (270520771060707342894536151828455587170625002822505298075391009) (1535397498704342495953256398748389452860000693477330048726063091964515361) := rfl
  have hBridge2 : q11EdgeS000G003082F01LogP2 = N3.frac (418279979194505688992306081007700211629761) (1330905498101857557108722620506639180053888859841) := rfl
  have hBridge3 : q11EdgeS000G003082F01LogY = N3.frac (-25431195087) (1074080432689) := rfl
  have hInt4 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25431195087 : Int) * (-25431195087 : Int) * (1153648775885389459770721 : Int) = (646745683553052937569 : Int) * 1074080432689 * 1074080432689 := rfl
  have hBridge8 : (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) = N3.frac (646745683553052937569) (1153648775885389459770721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F01LogY ^ 2) = (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) := pow_two q11EdgeS000G003082F01LogY
  have hBridge10 : (q11EdgeS000G003082F01LogY ^ 2) = N3.frac (646745683553052937569) (1153648775885389459770721) := hBridge9.trans hBridge8
  have hInt11 : (1330905498101857557108722620506639180053888859841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1535397498704342495953256398748389452860000693477330048726063091964515361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (418279979194505688992306081007700211629761 : Int) * (646745683553052937569 : Int) * (1535397498704342495953256398748389452860000693477330048726063091964515361 : Int) = (270520771060707342894536151828455587170625002822505298075391009 : Int) * 1330905498101857557108722620506639180053888859841 * 1153648775885389459770721 := rfl
  have hBridge15 : (q11EdgeS000G003082F01LogP2 * (q11EdgeS000G003082F01LogY ^ 2)) = N3.frac (270520771060707342894536151828455587170625002822505298075391009) (1535397498704342495953256398748389452860000693477330048726063091964515361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1535397498704342495953256398748389452860000693477330048726063091964515361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1535397498704342495953256398748389452860000693477330048726063091964515361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (270520771060707342894536151828455587170625002822505298075391009 : Int) * 1535397498704342495953256398748389452860000693477330048726063091964515361 = (270520771060707342894536151828455587170625002822505298075391009 : Int) * 1535397498704342495953256398748389452860000693477330048726063091964515361 := rfl
  have hBridge19 : (q11EdgeS000G003082F01LogP2 * (q11EdgeS000G003082F01LogY ^ 2)) = q11EdgeS000G003082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F01LogY ^ 2) 2 q11EdgeS000G003082F01LogP2 q11EdgeS000G003082F01LogP3 q11EdgeS000G003082F01LogP2_exact hBridge19
theorem q11EdgeS000G003082F01LogP4_exact : (q11EdgeS000G003082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G003082F01LogP4 := by
  have hBridge1 : q11EdgeS000G003082F01LogP4 = N3.frac (174958140994956112051997100501317985688228258036483023811592815012425106555740917121) (1771309444877753569548070800718663950514574586218051785218743671701129422364862349974962942545281) := rfl
  have hBridge2 : q11EdgeS000G003082F01LogP3 = N3.frac (270520771060707342894536151828455587170625002822505298075391009) (1535397498704342495953256398748389452860000693477330048726063091964515361) := rfl
  have hBridge3 : q11EdgeS000G003082F01LogY = N3.frac (-25431195087) (1074080432689) := rfl
  have hInt4 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25431195087 : Int) * (-25431195087 : Int) * (1153648775885389459770721 : Int) = (646745683553052937569 : Int) * 1074080432689 * 1074080432689 := rfl
  have hBridge8 : (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) = N3.frac (646745683553052937569) (1153648775885389459770721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F01LogY ^ 2) = (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) := pow_two q11EdgeS000G003082F01LogY
  have hBridge10 : (q11EdgeS000G003082F01LogY ^ 2) = N3.frac (646745683553052937569) (1153648775885389459770721) := hBridge9.trans hBridge8
  have hInt11 : (1535397498704342495953256398748389452860000693477330048726063091964515361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1771309444877753569548070800718663950514574586218051785218743671701129422364862349974962942545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (270520771060707342894536151828455587170625002822505298075391009 : Int) * (646745683553052937569 : Int) * (1771309444877753569548070800718663950514574586218051785218743671701129422364862349974962942545281 : Int) = (174958140994956112051997100501317985688228258036483023811592815012425106555740917121 : Int) * 1535397498704342495953256398748389452860000693477330048726063091964515361 * 1153648775885389459770721 := rfl
  have hBridge15 : (q11EdgeS000G003082F01LogP3 * (q11EdgeS000G003082F01LogY ^ 2)) = N3.frac (174958140994956112051997100501317985688228258036483023811592815012425106555740917121) (1771309444877753569548070800718663950514574586218051785218743671701129422364862349974962942545281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1771309444877753569548070800718663950514574586218051785218743671701129422364862349974962942545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1771309444877753569548070800718663950514574586218051785218743671701129422364862349974962942545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (174958140994956112051997100501317985688228258036483023811592815012425106555740917121 : Int) * 1771309444877753569548070800718663950514574586218051785218743671701129422364862349974962942545281 = (174958140994956112051997100501317985688228258036483023811592815012425106555740917121 : Int) * 1771309444877753569548070800718663950514574586218051785218743671701129422364862349974962942545281 := rfl
  have hBridge19 : (q11EdgeS000G003082F01LogP3 * (q11EdgeS000G003082F01LogY ^ 2)) = q11EdgeS000G003082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F01LogY ^ 2) 3 q11EdgeS000G003082F01LogP3 q11EdgeS000G003082F01LogP4 q11EdgeS000G003082F01LogP3_exact hBridge19
theorem q11EdgeS000G003082F01LogP5_exact : (q11EdgeS000G003082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G003082F01LogP5 := by
  have hBridge1 : q11EdgeS000G003082F01LogP5 = N3.frac (113153422490954304072965158460332663959441844344753990443006526755504710565256145429727892698059216218849) (2043468972797449142748099123605468175765452952986178688015459909710380870330392983446011425526028986161042841634420517601) := rfl
  have hBridge2 : q11EdgeS000G003082F01LogP4 = N3.frac (174958140994956112051997100501317985688228258036483023811592815012425106555740917121) (1771309444877753569548070800718663950514574586218051785218743671701129422364862349974962942545281) := rfl
  have hBridge3 : q11EdgeS000G003082F01LogY = N3.frac (-25431195087) (1074080432689) := rfl
  have hInt4 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25431195087 : Int) * (-25431195087 : Int) * (1153648775885389459770721 : Int) = (646745683553052937569 : Int) * 1074080432689 * 1074080432689 := rfl
  have hBridge8 : (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) = N3.frac (646745683553052937569) (1153648775885389459770721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F01LogY ^ 2) = (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) := pow_two q11EdgeS000G003082F01LogY
  have hBridge10 : (q11EdgeS000G003082F01LogY ^ 2) = N3.frac (646745683553052937569) (1153648775885389459770721) := hBridge9.trans hBridge8
  have hInt11 : (1771309444877753569548070800718663950514574586218051785218743671701129422364862349974962942545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2043468972797449142748099123605468175765452952986178688015459909710380870330392983446011425526028986161042841634420517601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (174958140994956112051997100501317985688228258036483023811592815012425106555740917121 : Int) * (646745683553052937569 : Int) * (2043468972797449142748099123605468175765452952986178688015459909710380870330392983446011425526028986161042841634420517601 : Int) = (113153422490954304072965158460332663959441844344753990443006526755504710565256145429727892698059216218849 : Int) * 1771309444877753569548070800718663950514574586218051785218743671701129422364862349974962942545281 * 1153648775885389459770721 := rfl
  have hBridge15 : (q11EdgeS000G003082F01LogP4 * (q11EdgeS000G003082F01LogY ^ 2)) = N3.frac (113153422490954304072965158460332663959441844344753990443006526755504710565256145429727892698059216218849) (2043468972797449142748099123605468175765452952986178688015459909710380870330392983446011425526028986161042841634420517601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2043468972797449142748099123605468175765452952986178688015459909710380870330392983446011425526028986161042841634420517601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2043468972797449142748099123605468175765452952986178688015459909710380870330392983446011425526028986161042841634420517601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113153422490954304072965158460332663959441844344753990443006526755504710565256145429727892698059216218849 : Int) * 2043468972797449142748099123605468175765452952986178688015459909710380870330392983446011425526028986161042841634420517601 = (113153422490954304072965158460332663959441844344753990443006526755504710565256145429727892698059216218849 : Int) * 2043468972797449142748099123605468175765452952986178688015459909710380870330392983446011425526028986161042841634420517601 := rfl
  have hBridge19 : (q11EdgeS000G003082F01LogP4 * (q11EdgeS000G003082F01LogY ^ 2)) = q11EdgeS000G003082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F01LogY ^ 2) 4 q11EdgeS000G003082F01LogP4 q11EdgeS000G003082F01LogP5 q11EdgeS000G003082F01LogP4_exact hBridge19
theorem q11EdgeS000G003082F01LogP6_exact : (q11EdgeS000G003082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G003082F01LogP6 := by
  have hBridge1 : q11EdgeS000G003082F01LogP6 = N3.frac (73181487575279635414067964441328519362333252883260253704523173109086379338615576665228716165997905484901848653815168238038081) (2357445479027551416539508350787198001348676788759658974188653354336789953540717953158756609326677892847981993342359022638806946579571583604960321) := rfl
  have hBridge2 : q11EdgeS000G003082F01LogP5 = N3.frac (113153422490954304072965158460332663959441844344753990443006526755504710565256145429727892698059216218849) (2043468972797449142748099123605468175765452952986178688015459909710380870330392983446011425526028986161042841634420517601) := rfl
  have hBridge3 : q11EdgeS000G003082F01LogY = N3.frac (-25431195087) (1074080432689) := rfl
  have hInt4 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25431195087 : Int) * (-25431195087 : Int) * (1153648775885389459770721 : Int) = (646745683553052937569 : Int) * 1074080432689 * 1074080432689 := rfl
  have hBridge8 : (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) = N3.frac (646745683553052937569) (1153648775885389459770721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F01LogY ^ 2) = (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) := pow_two q11EdgeS000G003082F01LogY
  have hBridge10 : (q11EdgeS000G003082F01LogY ^ 2) = N3.frac (646745683553052937569) (1153648775885389459770721) := hBridge9.trans hBridge8
  have hInt11 : (2043468972797449142748099123605468175765452952986178688015459909710380870330392983446011425526028986161042841634420517601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2357445479027551416539508350787198001348676788759658974188653354336789953540717953158756609326677892847981993342359022638806946579571583604960321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (113153422490954304072965158460332663959441844344753990443006526755504710565256145429727892698059216218849 : Int) * (646745683553052937569 : Int) * (2357445479027551416539508350787198001348676788759658974188653354336789953540717953158756609326677892847981993342359022638806946579571583604960321 : Int) = (73181487575279635414067964441328519362333252883260253704523173109086379338615576665228716165997905484901848653815168238038081 : Int) * 2043468972797449142748099123605468175765452952986178688015459909710380870330392983446011425526028986161042841634420517601 * 1153648775885389459770721 := rfl
  have hBridge15 : (q11EdgeS000G003082F01LogP5 * (q11EdgeS000G003082F01LogY ^ 2)) = N3.frac (73181487575279635414067964441328519362333252883260253704523173109086379338615576665228716165997905484901848653815168238038081) (2357445479027551416539508350787198001348676788759658974188653354336789953540717953158756609326677892847981993342359022638806946579571583604960321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2357445479027551416539508350787198001348676788759658974188653354336789953540717953158756609326677892847981993342359022638806946579571583604960321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2357445479027551416539508350787198001348676788759658974188653354336789953540717953158756609326677892847981993342359022638806946579571583604960321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73181487575279635414067964441328519362333252883260253704523173109086379338615576665228716165997905484901848653815168238038081 : Int) * 2357445479027551416539508350787198001348676788759658974188653354336789953540717953158756609326677892847981993342359022638806946579571583604960321 = (73181487575279635414067964441328519362333252883260253704523173109086379338615576665228716165997905484901848653815168238038081 : Int) * 2357445479027551416539508350787198001348676788759658974188653354336789953540717953158756609326677892847981993342359022638806946579571583604960321 := rfl
  have hBridge19 : (q11EdgeS000G003082F01LogP5 * (q11EdgeS000G003082F01LogY ^ 2)) = q11EdgeS000G003082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F01LogY ^ 2) 5 q11EdgeS000G003082F01LogP5 q11EdgeS000G003082F01LogP6 q11EdgeS000G003082F01LogP5_exact hBridge19
def q11EdgeS000G003082F01LogPositive : QI := ⟨((93638035565 : Rat) / 34359738368), ((1498208569041 : Rat) / 549755813888)⟩
theorem q11EdgeS000G003082F01LogPositive_exact : logPos q11EdgeS000G003082F01LogArgument q11EdgeS000G003082F01LogK = q11EdgeS000G003082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G003082F01LogArgument q11EdgeS000G003082F01LogK q11EdgeS000G003082F01LogDown q11EdgeS000G003082F01LogUp q11EdgeS000G003082F01LogY q11EdgeS000G003082F01LogH0 q11EdgeS000G003082F01LogP6 q11EdgeS000G003082F01LogPositive
    q11EdgeS000G003082F01LogDown_exact q11EdgeS000G003082F01LogUp_exact q11EdgeS000G003082F01LogY_exact q11EdgeS000G003082F01LogH0_exact q11EdgeS000G003082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F01LogDown = N3.frac (524324618801) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G003082F01LogUp = N3.frac (1048649237603) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G003082F01LogY = N3.frac (-25431195087) (1074080432689) := rfl
  have hBridge7 : q11EdgeS000G003082F01LogH0 = N3.frac (786882620962906197131635834835103121228348111962361857672311945799967042158731588175612785083024565134303283116266878235532) (786735554527017919958018162588105247669699386899678794885952065238496635077201298626714398827521159672001494029251899276385) := rfl
  have hBridge8 : q11EdgeS000G003082F01LogP6 = N3.frac (73181487575279635414067964441328519362333252883260253704523173109086379338615576665228716165997905484901848653815168238038081) (2357445479027551416539508350787198001348676788759658974188653354336789953540717953158756609326677892847981993342359022638806946579571583604960321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (524324618801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524324618800 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G003082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1074080432689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074080432688 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25431195087 : Int) * 1 < (0 : Int) * 1074080432689 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25431195086 rfl
  have hBridge16 : q11EdgeS000G003082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G003082F01LogY) = N3.frac (25431195087) (1074080432689) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25431195087) (1074080432689))
  have hInt18 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (786735554527017919958018162588105247669699386899678794885952065238496635077201298626714398827521159672001494029251899276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (845017264818199760209364916787552836501742226435765018246221474639077621783590905748134102987090441461806422025593329997754646799749265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25431195087 : Int) * (786882620962906197131635834835103121228348111962361857672311945799967042158731588175612785083024565134303283116266878235532 : Int) * (845017264818199760209364916787552836501742226435765018246221474639077621783590905748134102987090441461806422025593329997754646799749265 : Int) = (-20011365444277543289735910735131617951720731910062942803752292811959532127309056639363351153217801207943805148754376283564288627231284 : Int) * 1074080432689 * 786735554527017919958018162588105247669699386899678794885952065238496635077201298626714398827521159672001494029251899276385 := rfl
  have hBridge22 : (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogH0) = N3.frac (-20011365444277543289735910735131617951720731910062942803752292811959532127309056639363351153217801207943805148754376283564288627231284) (845017264818199760209364916787552836501742226435765018246221474639077621783590905748134102987090441461806422025593329997754646799749265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (845017264818199760209364916787552836501742226435765018246221474639077621783590905748134102987090441461806422025593329997754646799749265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (845017264818199760209364916787552836501742226435765018246221474639077621783590905748134102987090441461806422025593329997754646799749265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-20011365444277543289735910735131617951720731910062942803752292811959532127309056639363351153217801207943805148754376283564288627231284 : Int) * (845017264818199760209364916787552836501742226435765018246221474639077621783590905748134102987090441461806422025593329997754646799749265 : Int) = (-40022730888555086579471821470263235903441463820125885607504585623919064254618113278726702306435602415887610297508752567128577254462568 : Int) * 1 * 845017264818199760209364916787552836501742226435765018246221474639077621783590905748134102987090441461806422025593329997754646799749265 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogH0)) = N3.frac (-40022730888555086579471821470263235903441463820125885607504585623919064254618113278726702306435602415887610297508752567128577254462568) (845017264818199760209364916787552836501742226435765018246221474639077621783590905748134102987090441461806422025593329997754646799749265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2357445479027551416539508350787198001348676788759658974188653354336789953540717953158756609326677892847981993342359022638806946579571583604960321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2532086060154639300428950000476842423050502770828585562624630677540290587930322546708467733254836724101091277909641696347872911744925155086664720026356333169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25431195087 : Int) * (73181487575279635414067964441328519362333252883260253704523173109086379338615576665228716165997905484901848653815168238038081 : Int) * (2532086060154639300428950000476842423050502770828585562624630677540290587930322546708467733254836724101091277909641696347872911744925155086664720026356333169 : Int) = (1861092687283803006793396427984404541360353793581496748552843269649448045294818762670436370292043410419926246162121870301272492046108047 : Int) * 1074080432689 * 2357445479027551416539508350787198001348676788759658974188653354336789953540717953158756609326677892847981993342359022638806946579571583604960321 := rfl
  have hBridge32 : ((-q11EdgeS000G003082F01LogY) * q11EdgeS000G003082F01LogP6) = N3.frac (1861092687283803006793396427984404541360353793581496748552843269649448045294818762670436370292043410419926246162121870301272492046108047) (2532086060154639300428950000476842423050502770828585562624630677540290587930322546708467733254836724101091277909641696347872911744925155086664720026356333169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1074080432689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25431195087 : Int) * (-25431195087 : Int) * (1153648775885389459770721 : Int) = (646745683553052937569 : Int) * 1074080432689 * 1074080432689 := rfl
  have hBridge37 : (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) = N3.frac (646745683553052937569) (1153648775885389459770721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G003082F01LogY ^ 2) = (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogY) := pow_two q11EdgeS000G003082F01LogY
  have hBridge39 : (q11EdgeS000G003082F01LogY ^ 2) = N3.frac (646745683553052937569) (1153648775885389459770721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1153648775885389459770721 - (646745683553052937569 : Int) * 1) * (1153648775885389459770721 : Int) = (1153002030201836406833152 : Int) * 1 * 1153648775885389459770721 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G003082F01LogY ^ 2)) = N3.frac (1153002030201836406833152) (1153648775885389459770721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2532086060154639300428950000476842423050502770828585562624630677540290587930322546708467733254836724101091277909641696347872911744925155086664720026356333169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1153648775885389459770721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2530666550366200397168297353961979969308073804735473286234319326418707213628831229588211393223570913397082065807923614067592065116441106727683176205834518528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1153002030201836406833152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1861092687283803006793396427984404541360353793581496748552843269649448045294818762670436370292043410419926246162121870301272492046108047 : Int) * 1153648775885389459770721 * (2530666550366200397168297353961979969308073804735473286234319326418707213628831229588211393223570913397082065807923614067592065116441106727683176205834518528 : Int) = (1861092687283803006793396427984404541360353793581496748552843269649448045294818762670436370292043410419926246162121870301272492046108047 : Int) * 2532086060154639300428950000476842423050502770828585562624630677540290587930322546708467733254836724101091277909641696347872911744925155086664720026356333169 * (1153002030201836406833152 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G003082F01LogY) * q11EdgeS000G003082F01LogP6) / ((1 : Rat) - (q11EdgeS000G003082F01LogY ^ 2))) = N3.frac (1861092687283803006793396427984404541360353793581496748552843269649448045294818762670436370292043410419926246162121870301272492046108047) (2530666550366200397168297353961979969308073804735473286234319326418707213628831229588211393223570913397082065807923614067592065116441106727683176205834518528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2530666550366200397168297353961979969308073804735473286234319326418707213628831229588211393223570913397082065807923614067592065116441106727683176205834518528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1265333275183100198584148676980989984654036902367736643117159663209353606814415614794105696611785456698541032903961807033796032558220553363841588102917259264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1861092687283803006793396427984404541360353793581496748552843269649448045294818762670436370292043410419926246162121870301272492046108047 : Int) * (1265333275183100198584148676980989984654036902367736643117159663209353606814415614794105696611785456698541032903961807033796032558220553363841588102917259264 : Int) = (1861092687283803006793396427984404541360353793581496748552843269649448045294818762670436370292043410419926246162121870301272492046108047 : Int) * 1 * 2530666550366200397168297353961979969308073804735473286234319326418707213628831229588211393223570913397082065807923614067592065116441106727683176205834518528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G003082F01LogY) * q11EdgeS000G003082F01LogP6) / ((1 : Rat) - (q11EdgeS000G003082F01LogY ^ 2)))) = N3.frac (1861092687283803006793396427984404541360353793581496748552843269649448045294818762670436370292043410419926246162121870301272492046108047) (1265333275183100198584148676980989984654036902367736643117159663209353606814415614794105696611785456698541032903961807033796032558220553363841588102917259264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G003082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G003082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G003082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G003082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1048649237603 : Int) * 549755813888 - (524324618801 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G003082F01LogUp - q11EdgeS000G003082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048649237602 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (524324618801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1048649237602 : Int) = (1 : Int) * 1099511627776 * (524324618801 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G003082F01LogUp - q11EdgeS000G003082F01LogDown) / q11EdgeS000G003082F01LogDown) = N3.frac (1) (1048649237602) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (845017264818199760209364916787552836501742226435765018246221474639077621783590905748134102987090441461806422025593329997754646799749265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1265333275183100198584148676980989984654036902367736643117159663209353606814415614794105696611785456698541032903961807033796032558220553363841588102917259264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (487153310945493576454897240637681144091804207411578607600106470335601138623550011695730693195537400828938297668025295708011472534914913045079011419623144816640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-40022730888555086579471821470263235903441463820125885607504585623919064254618113278726702306435602415887610297508752567128577254462568 : Int) * 1265333275183100198584148676980989984654036902367736643117159663209353606814415614794105696611785456698541032903961807033796032558220553363841588102917259264 - (1861092687283803006793396427984404541360353793581496748552843269649448045294818762670436370292043410419926246162121870301272492046108047 : Int) * 845017264818199760209364916787552836501742226435765018246221474639077621783590905748134102987090441461806422025593329997754646799749265) * (487153310945493576454897240637681144091804207411578607600106470335601138623550011695730693195537400828938297668025295708011472534914913045079011419623144816640 : Int) = (-23073144984362881394292985672850248631979740715299118033052672281498312087087781444273261838972803130604068536040238332534827860617259647443700201118054325263 : Int) * 845017264818199760209364916787552836501742226435765018246221474639077621783590905748134102987090441461806422025593329997754646799749265 * 1265333275183100198584148676980989984654036902367736643117159663209353606814415614794105696611785456698541032903961807033796032558220553363841588102917259264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082F01LogY) * q11EdgeS000G003082F01LogP6) / ((1 : Rat) - (q11EdgeS000G003082F01LogY ^ 2))))) = N3.frac (-23073144984362881394292985672850248631979740715299118033052672281498312087087781444273261838972803130604068536040238332534827860617259647443700201118054325263) (487153310945493576454897240637681144091804207411578607600106470335601138623550011695730693195537400828938297668025295708011472534914913045079011419623144816640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G003082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (487153310945493576454897240637681144091804207411578607600106470335601138623550011695730693195537400828938297668025295708011472534914913045079011419623144816640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (46458560080098493237962459625022997292690678349645481834421774896202195989947320146153516120485057909864263312151460238267085317126742653377438680612864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-23073144984362881394292985672850248631979740715299118033052672281498312087087781444273261838972803130604068536040238332534827860617259647443700201118054325263 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 487153310945493576454897240637681144091804207411578607600106470335601138623550011695730693195537400828938297668025295708011472534914913045079011419623144816640) * (46458560080098493237962459625022997292690678349645481834421774896202195989947320146153516120485057909864263312151460238267085317126742653377438680612864000000000000000000000 : Int) = (126610053152549933361108240741501200089347338454634819057821665818619022428185553829977284755755855196280026504264090607019127801008153793193638959203522731644913225207551777 : Int) * 487153310945493576454897240637681144091804207411578607600106470335601138623550011695730693195537400828938297668025295708011472534914913045079011419623144816640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082F01LogY) * q11EdgeS000G003082F01LogP6) / ((1 : Rat) - (q11EdgeS000G003082F01LogY ^ 2))))) + ((q11EdgeS000G003082F01LogK : Rat) * L2.lo)) = N3.frac (126610053152549933361108240741501200089347338454634819057821665818619022428185553829977284755755855196280026504264090607019127801008153793193638959203522731644913225207551777) (46458560080098493237962459625022997292690678349645481834421774896202195989947320146153516120485057909864263312151460238267085317126742653377438680612864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (845017264818199760209364916787552836501742226435765018246221474639077621783590905748134102987090441461806422025593329997754646799749265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1265333275183100198584148676980989984654036902367736643117159663209353606814415614794105696611785456698541032903961807033796032558220553363841588102917259264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (487153310945493576454897240637681144091804207411578607600106470335601138623550011695730693195537400828938297668025295708011472534914913045079011419623144816640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-40022730888555086579471821470263235903441463820125885607504585623919064254618113278726702306435602415887610297508752567128577254462568 : Int) * 1265333275183100198584148676980989984654036902367736643117159663209353606814415614794105696611785456698541032903961807033796032558220553363841588102917259264 + (1861092687283803006793396427984404541360353793581496748552843269649448045294818762670436370292043410419926246162121870301272492046108047 : Int) * 845017264818199760209364916787552836501742226435765018246221474639077621783590905748134102987090441461806422025593329997754646799749265) * (487153310945493576454897240637681144091804207411578607600106470335601138623550011695730693195537400828938297668025295708011472534914913045079011419623144816640 : Int) = (-23073144984362881392859944303641720316748825465751126536205199860440559590702092126643186844095792683347832530915364906511484651072425807311720382242551129073 : Int) * 845017264818199760209364916787552836501742226435765018246221474639077621783590905748134102987090441461806422025593329997754646799749265 * 1265333275183100198584148676980989984654036902367736643117159663209353606814415614794105696611785456698541032903961807033796032558220553363841588102917259264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082F01LogY) * q11EdgeS000G003082F01LogP6) / ((1 : Rat) - (q11EdgeS000G003082F01LogY ^ 2))))) = N3.frac (-23073144984362881392859944303641720316748825465751126536205199860440559590702092126643186844095792683347832530915364906511484651072425807311720382242551129073) (487153310945493576454897240637681144091804207411578607600106470335601138623550011695730693195537400828938297668025295708011472534914913045079011419623144816640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (487153310945493576454897240637681144091804207411578607600106470335601138623550011695730693195537400828938297668025295708011472534914913045079011419623144816640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048649237602 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (487153310945493576454897240637681144091804207411578607600106470335601138623550011695730693195537400828938297668025295708011472534914913045079011419623144816640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-23073144984362881392859944303641720316748825465751126536205199860440559590702092126643186844095792683347832530915364906511484651072425807311720382242551129073 : Int) * 1048649237602 + (1 : Int) * 487153310945493576454897240637681144091804207411578607600106470335601138623550011695730693195537400828938297668025295708011472534914913045079011419623144816640) * (487153310945493576454897240637681144091804207411578607600106470335601138623550011695730693195537400828938297668025295708011472534914913045079011419623144816640 : Int) = (-23073144983898328238690403266112854469640690961732308243781028673482688933531182457629941387502992122022795813312464296504099380373406036247790250508146336753 : Int) * 487153310945493576454897240637681144091804207411578607600106470335601138623550011695730693195537400828938297668025295708011472534914913045079011419623144816640 * 1048649237602 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082F01LogY) * q11EdgeS000G003082F01LogP6) / ((1 : Rat) - (q11EdgeS000G003082F01LogY ^ 2))))) + ((q11EdgeS000G003082F01LogUp - q11EdgeS000G003082F01LogDown) / q11EdgeS000G003082F01LogDown)) = N3.frac (-23073144983898328238690403266112854469640690961732308243781028673482688933531182457629941387502992122022795813312464296504099380373406036247790250508146336753) (487153310945493576454897240637681144091804207411578607600106470335601138623550011695730693195537400828938297668025295708011472534914913045079011419623144816640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G003082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (487153310945493576454897240637681144091804207411578607600106470335601138623550011695730693195537400828938297668025295708011472534914913045079011419623144816640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (46458560080098493237962459625022997292690678349645481834421774896202195989947320146153516120485057909864263312151460238267085317126742653377438680612864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-23073144983898328238690403266112854469640690961732308243781028673482688933531182457629941387502992122022795813312464296504099380373406036247790250508146336753 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 487153310945493576454897240637681144091804207411578607600106470335601138623550011695730693195537400828938297668025295708011472534914913045079011419623144816640) * (46458560080098493237962459625022997292690678349645481834421774896202195989947320146153516120485057909864263312151460238267085317126742653377438680612864000000000000000000000 : Int) = (126610053152594236602604440888225840789512003554362214531839654065313772029927060870762666550300457691031403180395331798820817108308335639242752789841413322378471502879221983 : Int) * 487153310945493576454897240637681144091804207411578607600106470335601138623550011695730693195537400828938297668025295708011472534914913045079011419623144816640 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082F01LogY) * q11EdgeS000G003082F01LogP6) / ((1 : Rat) - (q11EdgeS000G003082F01LogY ^ 2))))) + ((q11EdgeS000G003082F01LogUp - q11EdgeS000G003082F01LogDown) / q11EdgeS000G003082F01LogDown)) + ((q11EdgeS000G003082F01LogK : Rat) * L2.hi)) = N3.frac (126610053152594236602604440888225840789512003554362214531839654065313772029927060870762666550300457691031403180395331798820817108308335639242752789841413322378471502879221983) (46458560080098493237962459625022997292690678349645481834421774896202195989947320146153516120485057909864263312151460238267085317126742653377438680612864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (46458560080098493237962459625022997292690678349645481834421774896202195989947320146153516120485057909864263312151460238267085317126742653377438680612864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2996417138080 : Int) * 46458560080098493237962459625022997292690678349645481834421774896202195989947320146153516120485057909864263312151460238267085317126742653377438680612864000000000000000000000 ≤ (126610053152549933361108240741501200089347338454634819057821665818619022428185553829977284755755855196280026504264090607019127801008153793193638959203522731644913225207551777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39595002376742908926706246147978218570197973012003282837527749202948871463549412832809248426257446555413093666778455046147160936996584200026607832055446278225329777071357952 rfl
  have hInt115 : (126610053152549933361108240741501200089347338454634819057821665818619022428185553829977284755755855196280026504264090607019127801008153793193638959203522731644913225207551777 : Int) * 1099511627776 < ((2996417138080 : Int)+1) * 46458560080098493237962459625022997292690678349645481834421774896202195989947320146153516120485057909864263312151460238267085317126742653377438680612864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6863557703355584311256213477044778722492705337642198996894025693253324526397907313344267694227611354451169645373005192119924380130158453350830848557417721774670222928642047 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082F01LogY) * q11EdgeS000G003082F01LogP6) / ((1 : Rat) - (q11EdgeS000G003082F01LogY ^ 2))))) + ((q11EdgeS000G003082F01LogK : Rat) * L2.lo))) = N3.frac (2996417138080) 1099511627776 := root129_rdn_cert (2996417138080 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (46458560080098493237962459625022997292690678349645481834421774896202195989947320146153516120485057909864263312151460238267085317126742653377438680612864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2996417138082 : Int)-1) * 46458560080098493237962459625022997292690678349645481834421774896202195989947320146153516120485057909864263312151460238267085317126742653377438680612864000000000000000000000 < (126610053152594236602604440888225840789512003554362214531839654065313772029927060870762666550300457691031403180395331798820817108308335639242752789841413322378471502879221983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41848371469884668732643517609746496316673266160771173231286360710278806270902051072027617944729054235530199359764631264116897030135623913631032991891466069562433256772599807 rfl
  have hInt119 : (126610053152594236602604440888225840789512003554362214531839654065313772029927060870762666550300457691031403180395331798820817108308335639242752789841413322378471502879221983 : Int) * 1099511627776 ≤ (2996417138082 : Int) * 46458560080098493237962459625022997292690678349645481834421774896202195989947320146153516120485057909864263312151460238267085317126742653377438680612864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4610188610213824505318942015276500976017412188874308603135414185923389719045269074125898175756003674334063952386828974150188286991118739746405688721397930437566743227400192 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082F01LogY) * q11EdgeS000G003082F01LogP6) / ((1 : Rat) - (q11EdgeS000G003082F01LogY ^ 2))))) + ((q11EdgeS000G003082F01LogUp - q11EdgeS000G003082F01LogDown) / q11EdgeS000G003082F01LogDown)) + ((q11EdgeS000G003082F01LogK : Rat) * L2.hi))) = N3.frac (2996417138082) 1099511627776 := root129_rup_cert (2996417138082 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G003082F01LogPositive.lo = N3.frac (93638035565) (34359738368) := rfl
  have hBridge122 : q11EdgeS000G003082F01LogPositive.hi = N3.frac (1498208569041) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2996417138080 : Int) * 34359738368 = (93638035565 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082F01LogY) * q11EdgeS000G003082F01LogP6) / ((1 : Rat) - (q11EdgeS000G003082F01LogY ^ 2))))) + ((q11EdgeS000G003082F01LogK : Rat) * L2.lo))) = q11EdgeS000G003082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2996417138082 : Int) * 549755813888 = (1498208569041 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G003082F01LogY * q11EdgeS000G003082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082F01LogY) * q11EdgeS000G003082F01LogP6) / ((1 : Rat) - (q11EdgeS000G003082F01LogY ^ 2))))) + ((q11EdgeS000G003082F01LogUp - q11EdgeS000G003082F01LogDown) / q11EdgeS000G003082F01LogDown)) + ((q11EdgeS000G003082F01LogK : Rat) * L2.hi))) = q11EdgeS000G003082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G003082F01LogValue : QI := ⟨((93638035565 : Rat) / 34359738368), ((1498208569041 : Rat) / 549755813888)⟩
theorem q11EdgeS000G003082F01LogValue_exact : logI q11EdgeS000G003082F01LogArgument = q11EdgeS000G003082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G003082F01LogArgument q11EdgeS000G003082F01LogK q11EdgeS000G003082F01LogPositive q11EdgeS000G003082F01LogValue q11EdgeS000G003082F01LogK_exact q11EdgeS000G003082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F01LogArgument = N3.frac (381501868694015299709462708696858911158086441) (25000360321062689776075068417449436025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25000360321062689776075068417449436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25000360321062689776075068417449436024999999 rfl
  have hInt7 : (0 : Int) * 25000360321062689776075068417449436025000000 < (381501868694015299709462708696858911158086441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381501868694015299709462708696858911158086440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G003082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082F01LogPositive.lo = N3.frac (93638035565) (34359738368) := rfl
  have hBridge10 : q11EdgeS000G003082F01LogPositive.hi = N3.frac (1498208569041) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G003082F01LogValue.lo = N3.frac (93638035565) (34359738368) := rfl
  have hBridge12 : q11EdgeS000G003082F01LogValue.hi = N3.frac (1498208569041) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (93638035565 : Int) * 34359738368 = (93638035565 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS000G003082F01LogPositive.lo = q11EdgeS000G003082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1498208569041 : Int) * 549755813888 = (1498208569041 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G003082F01LogPositive.hi = q11EdgeS000G003082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G003082F01AtanMagnitude : Rat := ((19532048635961796883021 : Rat) / 30737215850000000000)
def q11EdgeS000G003082F01AtanReduced : Rat := ((30737215850000000000 : Rat) / 19532048635961796883021)
def q11EdgeS000G003082F01AtanRatio : Rat := ((30737215850000000000 : Rat) / 19532048635961796883021)
def q11EdgeS000G003082F01AtanDown : Rat := ((1730280671 : Rat) / 1099511627776)
def q11EdgeS000G003082F01AtanUp : Rat := ((54071271 : Rat) / 34359738368)
def q11EdgeS000G003082F01AtanIndex : Nat := 0
theorem q11EdgeS000G003082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G003082F01AtanArgument = q11EdgeS000G003082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G003082F01AtanArgument = N3.frac (19532048635961796883021) (30737215850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt5 : (0 : Int) * 30737215850000000000 ≤ (19532048635961796883021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19532048635961796883021 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G003082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G003082F01AtanMagnitude = N3.frac (19532048635961796883021) (30737215850000000000) := rfl
  have hInt8 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19532048635961796883021 : Int) * 30737215850000000000 = (19532048635961796883021 : Int) * 30737215850000000000 := rfl
  have hBridge11 : q11EdgeS000G003082F01AtanArgument = q11EdgeS000G003082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G003082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G003082F01AtanMagnitude = q11EdgeS000G003082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G003082F01AtanMagnitude = N3.frac (19532048635961796883021) (30737215850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt5 : (1 : Int) * 30737215850000000000 < (19532048635961796883021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19501311420111796883020 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G003082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19532048635961796883021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19532048635961796883021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 30737215850000000000 * (19532048635961796883021 : Int) = (30737215850000000000 : Int) * 1 * (19532048635961796883021 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G003082F01AtanMagnitude) = N3.frac (30737215850000000000) (19532048635961796883021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G003082F01AtanReduced = N3.frac (30737215850000000000) (19532048635961796883021) := rfl
  have hInt14 : (19532048635961796883021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19532048635961796883021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30737215850000000000 : Int) * 19532048635961796883021 = (30737215850000000000 : Int) * 19532048635961796883021 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G003082F01AtanMagnitude) = q11EdgeS000G003082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G003082F01AtanIndex_exact : atIdx q11EdgeS000G003082F01AtanReduced = q11EdgeS000G003082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G003082F01AtanReduced = N3.frac (30737215850000000000) (19532048635961796883021) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19532048635961796883021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19532048635961796883020 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (30737215850000000000 : Int) * 8 < (1 : Int) * 19532048635961796883021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19286150909161796883020 rfl
  have hBridge13 : q11EdgeS000G003082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G003082F01AtanIndex]
theorem q11EdgeS000G003082F01AtanRatio_exact : (q11EdgeS000G003082F01AtanReduced - (q11EdgeS000G003082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G003082F01AtanReduced * ((q11EdgeS000G003082F01AtanIndex : Rat) / 4)) = q11EdgeS000G003082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G003082F01AtanReduced = N3.frac (30737215850000000000) (19532048635961796883021) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G003082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G003082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G003082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G003082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19532048635961796883021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19532048635961796883021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((30737215850000000000 : Int) * 1 - (0 : Int) * 19532048635961796883021) * (19532048635961796883021 : Int) = (30737215850000000000 : Int) * 19532048635961796883021 * 1 := rfl
  have hBridge16 : (q11EdgeS000G003082F01AtanReduced - ((q11EdgeS000G003082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (30737215850000000000) (19532048635961796883021) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19532048635961796883021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30737215850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19532048635961796883021 * 1 := rfl
  have hBridge22 : (q11EdgeS000G003082F01AtanReduced * ((q11EdgeS000G003082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G003082F01AtanReduced * ((q11EdgeS000G003082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19532048635961796883021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19532048635961796883021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (30737215850000000000 : Int) * 1 * (19532048635961796883021 : Int) = (30737215850000000000 : Int) * 19532048635961796883021 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082F01AtanReduced - ((q11EdgeS000G003082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082F01AtanReduced * ((q11EdgeS000G003082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (30737215850000000000) (19532048635961796883021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G003082F01AtanRatio = N3.frac (30737215850000000000) (19532048635961796883021) := rfl
  have hInt35 : (19532048635961796883021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19532048635961796883021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (30737215850000000000 : Int) * 19532048635961796883021 = (30737215850000000000 : Int) * 19532048635961796883021 := rfl
  have hBridge38 : ((q11EdgeS000G003082F01AtanReduced - ((q11EdgeS000G003082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082F01AtanReduced * ((q11EdgeS000G003082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G003082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G003082F01AtanDown_exact : rdn q11EdgeS000G003082F01AtanRatio = q11EdgeS000G003082F01AtanDown := by
  have hBridge1 : q11EdgeS000G003082F01AtanRatio = N3.frac (30737215850000000000) (19532048635961796883021) := rfl
  have hInt2 : 0 < (19532048635961796883021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (1730280671 : Int) * 19532048635961796883021 ≤ (30737215850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12699154808480715612909 rfl
  have hInt4 : (30737215850000000000 : Int) * 1099511627776 < ((1730280671 : Int)+1) * 19532048635961796883021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6832893827481081270111 rfl
  have hBridge5 : (rdn q11EdgeS000G003082F01AtanRatio) = N3.frac (1730280671) 1099511627776 := root129_rdn_cert (1730280671 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082F01AtanDown = N3.frac (1730280671) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1730280671 : Int) * 1099511627776 = (1730280671 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G003082F01AtanRatio) = q11EdgeS000G003082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G003082F01AtanUp_exact : rup q11EdgeS000G003082F01AtanRatio = q11EdgeS000G003082F01AtanUp := by
  have hBridge1 : q11EdgeS000G003082F01AtanRatio = N3.frac (30737215850000000000) (19532048635961796883021) := rfl
  have hInt2 : 0 < (19532048635961796883021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((1730280672 : Int)-1) * 19532048635961796883021 < (30737215850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12699154808480715612908 rfl
  have hInt4 : (30737215850000000000 : Int) * 1099511627776 ≤ (1730280672 : Int) * 19532048635961796883021 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6832893827481081270112 rfl
  have hBridge5 : (rup q11EdgeS000G003082F01AtanRatio) = N3.frac (1730280672) 1099511627776 := root129_rup_cert (1730280672 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082F01AtanUp = N3.frac (54071271) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1730280672 : Int) * 34359738368 = (54071271 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G003082F01AtanRatio) = q11EdgeS000G003082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G003082F01AtanH0 : Rat := ((1278212634501025811653936853427951579169378757951477918976446907497913348791520023559025222287089720029035672205195209809299 : Rat) / (495 * 2 ^ 400))
def q11EdgeS000G003082F01AtanH1 : Rat := ((352437337246334767948297700250170351431159235718301463453716251300426203385906237932314991524910381 : Rat) / (495 * 2 ^ 320))
def q11EdgeS000G003082F01AtanH2 : Rat := ((174917549999928538756333080686236733767322647421803214399259203683743098899 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G003082F01AtanH3 : Rat := ((144688383404973074367948271024640538838987017845695 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G003082F01AtanH4 : Rat := ((13298157070920116995875767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G003082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082F01AtanP1 : Rat := ((2993871200436210241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G003082F01AtanP2 : Rat := ((8963264764801354555540197774353278081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G003082F01AtanP3 : Rat := ((26834860241223417008021405746739015428635474250853027521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G003082F01AtanP4 : Rat := ((80340115243929481798930840516588948542091212542198253052043188790515042561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G003082F01AtanP5 : Rat := ((240527957268526631421265487256925510762522698744648340969838726709696564014871208429659067201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G003082F01AtanP6 : Rat := ((720109724165993306452483513459664677938532653086646942344753682815534828452249157852552404525001324451583405441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G003082F01AtanH6_exact : hsum (-q11EdgeS000G003082F01AtanDown ^ 2) 6 0 = q11EdgeS000G003082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G003082F01AtanDown = N3.frac (1730280671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1730280671 : Int) * (1730280671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2993871200436210241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanDown) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F01AtanDown ^ 2) = (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanDown) := pow_two q11EdgeS000G003082F01AtanDown
  have hBridge8 : (q11EdgeS000G003082F01AtanDown ^ 2) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F01AtanDown ^ 2)) = N3.frac (-2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G003082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G003082F01AtanH5_exact : hsum (-q11EdgeS000G003082F01AtanDown ^ 2) 5 1 = q11EdgeS000G003082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G003082F01AtanDown = N3.frac (1730280671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1730280671 : Int) * (1730280671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2993871200436210241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanDown) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F01AtanDown ^ 2) = (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanDown) := pow_two q11EdgeS000G003082F01AtanDown
  have hBridge8 : (q11EdgeS000G003082F01AtanDown ^ 2) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F01AtanDown ^ 2)) = N3.frac (-2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2993871200436210241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F01AtanDown ^ 2)) * q11EdgeS000G003082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082F01AtanDown ^ 2)) * q11EdgeS000G003082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082F01AtanDown ^ 2)) * q11EdgeS000G003082F01AtanH6)) = q11EdgeS000G003082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F01AtanDown ^ 2) 5 0 q11EdgeS000G003082F01AtanH6 q11EdgeS000G003082F01AtanH5 q11EdgeS000G003082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0e3da1fa88f6dbee : q11EdgeS000G003082F01AtanH4 = N3.frac (13298157070920116995875767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G003082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F01AtanH4_exact : hsum (-q11EdgeS000G003082F01AtanDown ^ 2) 4 2 = q11EdgeS000G003082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G003082F01AtanDown = N3.frac (1730280671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1730280671 : Int) * (1730280671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2993871200436210241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanDown) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F01AtanDown ^ 2) = (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanDown) := pow_two q11EdgeS000G003082F01AtanDown
  have hBridge8 : (q11EdgeS000G003082F01AtanDown ^ 2) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F01AtanDown ^ 2)) = N3.frac (-2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F01AtanH4 = N3.frac (13298157070920116995875767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0e3da1fa88f6dbee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2993871200436210241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2993871200436210241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F01AtanDown ^ 2)) * q11EdgeS000G003082F01AtanH5) = N3.frac (-2993871200436210241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2993871200436210241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298157070920116995875767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082F01AtanDown ^ 2)) * q11EdgeS000G003082F01AtanH5)) = N3.frac (13298157070920116995875767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298157070920116995875767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298157070920116995875767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082F01AtanDown ^ 2)) * q11EdgeS000G003082F01AtanH5)) = q11EdgeS000G003082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F01AtanDown ^ 2) 4 1 q11EdgeS000G003082F01AtanH5 q11EdgeS000G003082F01AtanH4 q11EdgeS000G003082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1d73f043ccfcf3ed : q11EdgeS000G003082F01AtanH3 = N3.frac (144688383404973074367948271024640538838987017845695) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G003082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F01AtanH3_exact : hsum (-q11EdgeS000G003082F01AtanDown ^ 2) 3 3 = q11EdgeS000G003082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G003082F01AtanDown = N3.frac (1730280671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1730280671 : Int) * (1730280671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2993871200436210241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanDown) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F01AtanDown ^ 2) = (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanDown) := pow_two q11EdgeS000G003082F01AtanDown
  have hBridge8 : (q11EdgeS000G003082F01AtanDown ^ 2) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F01AtanDown ^ 2)) = N3.frac (-2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F01AtanH3 = N3.frac (144688383404973074367948271024640538838987017845695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1d73f043ccfcf3ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F01AtanH4 = N3.frac (13298157070920116995875767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0e3da1fa88f6dbee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2993871200436210241 : Int) * (13298157070920116995875767 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-39812969473504888075344895925729564329129847 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F01AtanDown ^ 2)) * q11EdgeS000G003082F01AtanH4) = N3.frac (-39812969473504888075344895925729564329129847) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-39812969473504888075344895925729564329129847 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688383404973074367948271024640538838987017845695 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082F01AtanDown ^ 2)) * q11EdgeS000G003082F01AtanH4)) = N3.frac (144688383404973074367948271024640538838987017845695) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688383404973074367948271024640538838987017845695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688383404973074367948271024640538838987017845695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082F01AtanDown ^ 2)) * q11EdgeS000G003082F01AtanH4)) = q11EdgeS000G003082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F01AtanDown ^ 2) 3 2 q11EdgeS000G003082F01AtanH4 q11EdgeS000G003082F01AtanH3 q11EdgeS000G003082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0b15a5eecb1cc125 : q11EdgeS000G003082F01AtanH2 = N3.frac (174917549999928538756333080686236733767322647421803214399259203683743098899) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G003082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F01AtanH2_exact : hsum (-q11EdgeS000G003082F01AtanDown ^ 2) 2 4 = q11EdgeS000G003082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G003082F01AtanDown = N3.frac (1730280671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1730280671 : Int) * (1730280671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2993871200436210241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanDown) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F01AtanDown ^ 2) = (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanDown) := pow_two q11EdgeS000G003082F01AtanDown
  have hBridge8 : (q11EdgeS000G003082F01AtanDown ^ 2) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F01AtanDown ^ 2)) = N3.frac (-2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F01AtanH2 = N3.frac (174917549999928538756333080686236733767322647421803214399259203683743098899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0b15a5eecb1cc125
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F01AtanH3 = N3.frac (144688383404973074367948271024640538838987017845695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1d73f043ccfcf3ed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2993871200436210241 : Int) * (144688383404973074367948271024640538838987017845695 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-61882626301974482674377462439859919651673776612490955962048845251785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F01AtanDown ^ 2)) * q11EdgeS000G003082F01AtanH3) = N3.frac (-61882626301974482674377462439859919651673776612490955962048845251785) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-61882626301974482674377462439859919651673776612490955962048845251785 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174917549999928538756333080686236733767322647421803214399259203683743098899 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082F01AtanDown ^ 2)) * q11EdgeS000G003082F01AtanH3)) = N3.frac (174917549999928538756333080686236733767322647421803214399259203683743098899) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174917549999928538756333080686236733767322647421803214399259203683743098899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174917549999928538756333080686236733767322647421803214399259203683743098899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082F01AtanDown ^ 2)) * q11EdgeS000G003082F01AtanH3)) = q11EdgeS000G003082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F01AtanDown ^ 2) 2 3 q11EdgeS000G003082F01AtanH3 q11EdgeS000G003082F01AtanH2 q11EdgeS000G003082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_830456edcbbc9d8c : q11EdgeS000G003082F01AtanH1 = N3.frac (352437337246334767948297700250170351431159235718301463453716251300426203385906237932314991524910381) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G003082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F01AtanH1_exact : hsum (-q11EdgeS000G003082F01AtanDown ^ 2) 1 5 = q11EdgeS000G003082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G003082F01AtanDown = N3.frac (1730280671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1730280671 : Int) * (1730280671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2993871200436210241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanDown) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F01AtanDown ^ 2) = (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanDown) := pow_two q11EdgeS000G003082F01AtanDown
  have hBridge8 : (q11EdgeS000G003082F01AtanDown ^ 2) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F01AtanDown ^ 2)) = N3.frac (-2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F01AtanH1 = N3.frac (352437337246334767948297700250170351431159235718301463453716251300426203385906237932314991524910381) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_830456edcbbc9d8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F01AtanH2 = N3.frac (174917549999928538756333080686236733767322647421803214399259203683743098899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0b15a5eecb1cc125
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2993871200436210241 : Int) * (174917549999928538756333080686236733767322647421803214399259203683743098899 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-523680615395646880881267805747478287010470546243587545613990240051367899452821473752819624659 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F01AtanDown ^ 2)) * q11EdgeS000G003082F01AtanH2) = N3.frac (-523680615395646880881267805747478287010470546243587545613990240051367899452821473752819624659) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-523680615395646880881267805747478287010470546243587545613990240051367899452821473752819624659 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352437337246334767948297700250170351431159235718301463453716251300426203385906237932314991524910381 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082F01AtanDown ^ 2)) * q11EdgeS000G003082F01AtanH2)) = N3.frac (352437337246334767948297700250170351431159235718301463453716251300426203385906237932314991524910381) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352437337246334767948297700250170351431159235718301463453716251300426203385906237932314991524910381 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352437337246334767948297700250170351431159235718301463453716251300426203385906237932314991524910381 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082F01AtanDown ^ 2)) * q11EdgeS000G003082F01AtanH2)) = q11EdgeS000G003082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F01AtanDown ^ 2) 1 4 q11EdgeS000G003082F01AtanH2 q11EdgeS000G003082F01AtanH1 q11EdgeS000G003082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_151cecb5e85731d1 : q11EdgeS000G003082F01AtanH0 = N3.frac (1278212634501025811653936853427951579169378757951477918976446907497913348791520023559025222287089720029035672205195209809299) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G003082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F01AtanH0_exact : hsum (-q11EdgeS000G003082F01AtanDown ^ 2) 0 6 = q11EdgeS000G003082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G003082F01AtanDown = N3.frac (1730280671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1730280671 : Int) * (1730280671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2993871200436210241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanDown) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F01AtanDown ^ 2) = (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanDown) := pow_two q11EdgeS000G003082F01AtanDown
  have hBridge8 : (q11EdgeS000G003082F01AtanDown ^ 2) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F01AtanDown ^ 2)) = N3.frac (-2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F01AtanH0 = N3.frac (1278212634501025811653936853427951579169378757951477918976446907497913348791520023559025222287089720029035672205195209809299) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_151cecb5e85731d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F01AtanH1 = N3.frac (352437337246334767948297700250170351431159235718301463453716251300426203385906237932314991524910381) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_830456edcbbc9d8c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2993871200436210241 : Int) * (352437337246334767948297700250170351431159235718301463453716251300426203385906237932314991524910381 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1055151993940225743136713539298623825609498987719874729473989707224106816367782649227586578506531736397921314799411821 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F01AtanDown ^ 2)) * q11EdgeS000G003082F01AtanH1) = N3.frac (-1055151993940225743136713539298623825609498987719874729473989707224106816367782649227586578506531736397921314799411821) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1055151993940225743136713539298623825609498987719874729473989707224106816367782649227586578506531736397921314799411821 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1278212634501025811653936853427951579169378757951477918976446907497913348791520023559025222287089720029035672205195209809299 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082F01AtanDown ^ 2)) * q11EdgeS000G003082F01AtanH1)) = N3.frac (1278212634501025811653936853427951579169378757951477918976446907497913348791520023559025222287089720029035672205195209809299) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1278212634501025811653936853427951579169378757951477918976446907497913348791520023559025222287089720029035672205195209809299 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1278212634501025811653936853427951579169378757951477918976446907497913348791520023559025222287089720029035672205195209809299 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082F01AtanDown ^ 2)) * q11EdgeS000G003082F01AtanH1)) = q11EdgeS000G003082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F01AtanDown ^ 2) 0 5 q11EdgeS000G003082F01AtanH1 q11EdgeS000G003082F01AtanH0 q11EdgeS000G003082F01AtanH1_exact hBridge33
theorem q11EdgeS000G003082F01AtanP0_exact : (q11EdgeS000G003082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G003082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G003082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8b9429f2783616a6 : q11EdgeS000G003082F01AtanP1 = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G003082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F01AtanP1_exact : (q11EdgeS000G003082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G003082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G003082F01AtanP1 = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8b9429f2783616a6
  have hBridge2 : q11EdgeS000G003082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082F01AtanDown = N3.frac (1730280671) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1730280671 : Int) * (1730280671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2993871200436210241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanDown) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F01AtanDown ^ 2) = (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanDown) := pow_two q11EdgeS000G003082F01AtanDown
  have hBridge10 : (q11EdgeS000G003082F01AtanDown ^ 2) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2993871200436210241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2993871200436210241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F01AtanP0 * (q11EdgeS000G003082F01AtanDown ^ 2)) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2993871200436210241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2993871200436210241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F01AtanP0 * (q11EdgeS000G003082F01AtanDown ^ 2)) = q11EdgeS000G003082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F01AtanDown ^ 2) 0 q11EdgeS000G003082F01AtanP0 q11EdgeS000G003082F01AtanP1 q11EdgeS000G003082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_96a0bfb6131395f0 : q11EdgeS000G003082F01AtanP2 = N3.frac (8963264764801354555540197774353278081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G003082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F01AtanP2_exact : (q11EdgeS000G003082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G003082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G003082F01AtanP2 = N3.frac (8963264764801354555540197774353278081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_96a0bfb6131395f0
  have hBridge2 : q11EdgeS000G003082F01AtanP1 = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8b9429f2783616a6
  have hBridge3 : q11EdgeS000G003082F01AtanDown = N3.frac (1730280671) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1730280671 : Int) * (1730280671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2993871200436210241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanDown) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F01AtanDown ^ 2) = (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanDown) := pow_two q11EdgeS000G003082F01AtanDown
  have hBridge10 : (q11EdgeS000G003082F01AtanDown ^ 2) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2993871200436210241 : Int) * (2993871200436210241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (8963264764801354555540197774353278081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F01AtanP1 * (q11EdgeS000G003082F01AtanDown ^ 2)) = N3.frac (8963264764801354555540197774353278081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8963264764801354555540197774353278081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (8963264764801354555540197774353278081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F01AtanP1 * (q11EdgeS000G003082F01AtanDown ^ 2)) = q11EdgeS000G003082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F01AtanDown ^ 2) 1 q11EdgeS000G003082F01AtanP1 q11EdgeS000G003082F01AtanP2 q11EdgeS000G003082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9a26b7f2507e88b2 : q11EdgeS000G003082F01AtanP3 = N3.frac (26834860241223417008021405746739015428635474250853027521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G003082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F01AtanP3_exact : (q11EdgeS000G003082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G003082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G003082F01AtanP3 = N3.frac (26834860241223417008021405746739015428635474250853027521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9a26b7f2507e88b2
  have hBridge2 : q11EdgeS000G003082F01AtanP2 = N3.frac (8963264764801354555540197774353278081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_96a0bfb6131395f0
  have hBridge3 : q11EdgeS000G003082F01AtanDown = N3.frac (1730280671) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1730280671 : Int) * (1730280671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2993871200436210241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanDown) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F01AtanDown ^ 2) = (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanDown) := pow_two q11EdgeS000G003082F01AtanDown
  have hBridge10 : (q11EdgeS000G003082F01AtanDown ^ 2) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8963264764801354555540197774353278081 : Int) * (2993871200436210241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (26834860241223417008021405746739015428635474250853027521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F01AtanP2 * (q11EdgeS000G003082F01AtanDown ^ 2)) = N3.frac (26834860241223417008021405746739015428635474250853027521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26834860241223417008021405746739015428635474250853027521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (26834860241223417008021405746739015428635474250853027521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F01AtanP2 * (q11EdgeS000G003082F01AtanDown ^ 2)) = q11EdgeS000G003082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F01AtanDown ^ 2) 2 q11EdgeS000G003082F01AtanP2 q11EdgeS000G003082F01AtanP3 q11EdgeS000G003082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_86b5e9b8d8db46f0 : q11EdgeS000G003082F01AtanP4 = N3.frac (80340115243929481798930840516588948542091212542198253052043188790515042561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G003082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F01AtanP4_exact : (q11EdgeS000G003082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G003082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G003082F01AtanP4 = N3.frac (80340115243929481798930840516588948542091212542198253052043188790515042561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_86b5e9b8d8db46f0
  have hBridge2 : q11EdgeS000G003082F01AtanP3 = N3.frac (26834860241223417008021405746739015428635474250853027521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9a26b7f2507e88b2
  have hBridge3 : q11EdgeS000G003082F01AtanDown = N3.frac (1730280671) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1730280671 : Int) * (1730280671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2993871200436210241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanDown) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F01AtanDown ^ 2) = (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanDown) := pow_two q11EdgeS000G003082F01AtanDown
  have hBridge10 : (q11EdgeS000G003082F01AtanDown ^ 2) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26834860241223417008021405746739015428635474250853027521 : Int) * (2993871200436210241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (80340115243929481798930840516588948542091212542198253052043188790515042561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F01AtanP3 * (q11EdgeS000G003082F01AtanDown ^ 2)) = N3.frac (80340115243929481798930840516588948542091212542198253052043188790515042561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80340115243929481798930840516588948542091212542198253052043188790515042561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (80340115243929481798930840516588948542091212542198253052043188790515042561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F01AtanP3 * (q11EdgeS000G003082F01AtanDown ^ 2)) = q11EdgeS000G003082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F01AtanDown ^ 2) 3 q11EdgeS000G003082F01AtanP3 q11EdgeS000G003082F01AtanP4 q11EdgeS000G003082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7b76a956edf67ad0 : q11EdgeS000G003082F01AtanP5 = N3.frac (240527957268526631421265487256925510762522698744648340969838726709696564014871208429659067201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G003082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F01AtanP5_exact : (q11EdgeS000G003082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G003082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G003082F01AtanP5 = N3.frac (240527957268526631421265487256925510762522698744648340969838726709696564014871208429659067201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7b76a956edf67ad0
  have hBridge2 : q11EdgeS000G003082F01AtanP4 = N3.frac (80340115243929481798930840516588948542091212542198253052043188790515042561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_86b5e9b8d8db46f0
  have hBridge3 : q11EdgeS000G003082F01AtanDown = N3.frac (1730280671) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1730280671 : Int) * (1730280671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2993871200436210241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanDown) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F01AtanDown ^ 2) = (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanDown) := pow_two q11EdgeS000G003082F01AtanDown
  have hBridge10 : (q11EdgeS000G003082F01AtanDown ^ 2) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80340115243929481798930840516588948542091212542198253052043188790515042561 : Int) * (2993871200436210241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (240527957268526631421265487256925510762522698744648340969838726709696564014871208429659067201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F01AtanP4 * (q11EdgeS000G003082F01AtanDown ^ 2)) = N3.frac (240527957268526631421265487256925510762522698744648340969838726709696564014871208429659067201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (240527957268526631421265487256925510762522698744648340969838726709696564014871208429659067201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (240527957268526631421265487256925510762522698744648340969838726709696564014871208429659067201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F01AtanP4 * (q11EdgeS000G003082F01AtanDown ^ 2)) = q11EdgeS000G003082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F01AtanDown ^ 2) 4 q11EdgeS000G003082F01AtanP4 q11EdgeS000G003082F01AtanP5 q11EdgeS000G003082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_757eb82e82838f70 : q11EdgeS000G003082F01AtanP6 = N3.frac (720109724165993306452483513459664677938532653086646942344753682815534828452249157852552404525001324451583405441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G003082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F01AtanP6_exact : (q11EdgeS000G003082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G003082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G003082F01AtanP6 = N3.frac (720109724165993306452483513459664677938532653086646942344753682815534828452249157852552404525001324451583405441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_757eb82e82838f70
  have hBridge2 : q11EdgeS000G003082F01AtanP5 = N3.frac (240527957268526631421265487256925510762522698744648340969838726709696564014871208429659067201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7b76a956edf67ad0
  have hBridge3 : q11EdgeS000G003082F01AtanDown = N3.frac (1730280671) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1730280671 : Int) * (1730280671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2993871200436210241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanDown) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F01AtanDown ^ 2) = (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanDown) := pow_two q11EdgeS000G003082F01AtanDown
  have hBridge10 : (q11EdgeS000G003082F01AtanDown ^ 2) = N3.frac (2993871200436210241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (240527957268526631421265487256925510762522698744648340969838726709696564014871208429659067201 : Int) * (2993871200436210241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (720109724165993306452483513459664677938532653086646942344753682815534828452249157852552404525001324451583405441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F01AtanP5 * (q11EdgeS000G003082F01AtanDown ^ 2)) = N3.frac (720109724165993306452483513459664677938532653086646942344753682815534828452249157852552404525001324451583405441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (720109724165993306452483513459664677938532653086646942344753682815534828452249157852552404525001324451583405441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (720109724165993306452483513459664677938532653086646942344753682815534828452249157852552404525001324451583405441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F01AtanP5 * (q11EdgeS000G003082F01AtanDown ^ 2)) = q11EdgeS000G003082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F01AtanDown ^ 2) 5 q11EdgeS000G003082F01AtanP5 q11EdgeS000G003082F01AtanP6 q11EdgeS000G003082F01AtanP5_exact hBridge19
def q11EdgeS000G003082F01AtanSeries : QI := ⟨((34758631376800185324550882561096039503781969437944659282824477808364848994153928759254749317446068630666593593440574638061207050212158815588811919983378192207 : Rat) / (6435 * 2 ^ 520)), ((34758631396888637245834292570036618911033011971761103864284252416715393104041539879351896697895166879347088904099349605043759297085267207579729397058701076657 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G003082F01AtanShifted : QI := ⟨((34758631376800185324550882561096039503781969437944659282824477808364848994153928759254749317446068630666593593440574638061207050212158815588811919983378192207 : Rat) / (6435 * 2 ^ 520)), ((34758631396888637245834292570036618911033011971761103864284252416715393104041539879351896697895166879347088904099349605043759297085267207579729397058701076657 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G003082F01AtanPositive : QI := ⟨((661090545389567020491770377762210366906725034275633976790802554110972961150402304572246422427772262100681595864014087720619470823068464950242544834363312119525880628124093651 : Rat) / (122737884521484375 * 2 ^ 520)), ((661090545389950177306950600127900441125418240521800937658956733016448691471972148665945774183741479210117672477055010364665869112870702588633336106698760659103074549788013357 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS000G003082F01AtanValue : QI := ⟨((1725378546935 : Rat) / 1099511627776), ((1725378546937 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_93ebedab5e83c8b5 : q11EdgeS000G003082F01AtanSeries.lo = N3.frac (34758631376800185324550882561096039503781969437944659282824477808364848994153928759254749317446068630666593593440574638061207050212158815588811919983378192207) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f5b7aae786cdf82e : q11EdgeS000G003082F01AtanSeries.hi = N3.frac (34758631396888637245834292570036618911033011971761103864284252416715393104041539879351896697895166879347088904099349605043759297085267207579729397058701076657) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F01AtanSeries_exact : atser q11EdgeS000G003082F01AtanRatio = q11EdgeS000G003082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G003082F01AtanRatio q11EdgeS000G003082F01AtanDown q11EdgeS000G003082F01AtanUp q11EdgeS000G003082F01AtanH0 q11EdgeS000G003082F01AtanP6 q11EdgeS000G003082F01AtanSeries
    q11EdgeS000G003082F01AtanDown_exact q11EdgeS000G003082F01AtanUp_exact q11EdgeS000G003082F01AtanH0_exact q11EdgeS000G003082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F01AtanDown = N3.frac (1730280671) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G003082F01AtanUp = N3.frac (54071271) (34359738368) := rfl
  have hBridge6 : q11EdgeS000G003082F01AtanH0 = N3.frac (1278212634501025811653936853427951579169378757951477918976446907497913348791520023559025222287089720029035672205195209809299) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_151cecb5e85731d1
  have hBridge7 : q11EdgeS000G003082F01AtanP6 = N3.frac (720109724165993306452483513459664677938532653086646942344753682815534828452249157852552404525001324451583405441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_757eb82e82838f70
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (1730280671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1730280671 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G003082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (1730280671 : Int) * (1278212634501025811653936853427951579169378757951477918976446907497913348791520023559025222287089720029035672205195209809299 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (2211666614905112691576893478540944708560702299961429799088250188301364440246848305473645969724829755409041982386141217314819655759629 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanH0) = N3.frac (2211666614905112691576893478540944708560702299961429799088250188301364440246848305473645969724829755409041982386141217314819655759629) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1730280671 : Int) * (720109724165993306452483513459664677938532653086646942344753682815534828452249157852552404525001324451583405441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1245991936723559813670111803285426130378483175738173692540378715631784772198227564308299293564182727947974441778918530911 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanP6) = N3.frac (1245991936723559813670111803285426130378483175738173692540378715631784772198227564308299293564182727947974441778918530911) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1245991936723559813670111803285426130378483175738173692540378715631784772198227564308299293564182727947974441778918530911 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1245991936723559813670111803285426130378483175738173692540378715631784772198227564308299293564182727947974441778918530911 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanP6) / (13 : Rat)) = N3.frac (1245991936723559813670111803285426130378483175738173692540378715631784772198227564308299293564182727947974441778918530911) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((2211666614905112691576893478540944708560702299961429799088250188301364440246848305473645969724829755409041982386141217314819655759629 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1245991936723559813670111803285426130378483175738173692540378715631784772198227564308299293564182727947974441778918530911 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (34758631376800185324550882561096039503781969437944659282824477808364848994153928759254749317446068630666593593440574638061207050212158815588811919983378192207 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanH0) - ((q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanP6) / (13 : Rat))) = N3.frac (34758631376800185324550882561096039503781969437944659282824477808364848994153928759254749317446068630666593593440574638061207050212158815588811919983378192207) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((2211666614905112691576893478540944708560702299961429799088250188301364440246848305473645969724829755409041982386141217314819655759629 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1245991936723559813670111803285426130378483175738173692540378715631784772198227564308299293564182727947974441778918530911 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (34758631376800185324550882561096040737313986794268874816235163060936718068852272740046704932420997106133518069685863303277507678753059484083509281112723794097 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanH0) + ((q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanP6) / (13 : Rat))) = N3.frac (34758631376800185324550882561096040737313986794268874816235163060936718068852272740046704932420997106133518069685863303277507678753059484083509281112723794097) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((54071271 : Int) * 1099511627776 - (1730280671 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G003082F01AtanUp - q11EdgeS000G003082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((34758631376800185324550882561096040737313986794268874816235163060936718068852272740046704932420997106133518069685863303277507678753059484083509281112723794097 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (34758631396888637245834292570036618911033011971761103864284252416715393104041539879351896697895166879347088904099349605043759297085267207579729397058701076657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanH0) + ((q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G003082F01AtanUp - q11EdgeS000G003082F01AtanDown)) = N3.frac (34758631396888637245834292570036618911033011971761103864284252416715393104041539879351896697895166879347088904099349605043759297085267207579729397058701076657) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G003082F01AtanSeries.lo = N3.frac (34758631376800185324550882561096039503781969437944659282824477808364848994153928759254749317446068630666593593440574638061207050212158815588811919983378192207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93ebedab5e83c8b5
  have hBridge52 : q11EdgeS000G003082F01AtanSeries.hi = N3.frac (34758631396888637245834292570036618911033011971761103864284252416715393104041539879351896697895166879347088904099349605043759297085267207579729397058701076657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5b7aae786cdf82e
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (34758631376800185324550882561096039503781969437944659282824477808364848994153928759254749317446068630666593593440574638061207050212158815588811919983378192207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (34758631376800185324550882561096039503781969437944659282824477808364848994153928759254749317446068630666593593440574638061207050212158815588811919983378192207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanH0) - ((q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanP6) / (13 : Rat))) = q11EdgeS000G003082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (34758631396888637245834292570036618911033011971761103864284252416715393104041539879351896697895166879347088904099349605043759297085267207579729397058701076657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (34758631396888637245834292570036618911033011971761103864284252416715393104041539879351896697895166879347088904099349605043759297085267207579729397058701076657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanH0) + ((q11EdgeS000G003082F01AtanDown * q11EdgeS000G003082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G003082F01AtanUp - q11EdgeS000G003082F01AtanDown)) = q11EdgeS000G003082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b53a353b6f02019f : q11EdgeS000G003082F01AtanShifted.lo = N3.frac (34758631376800185324550882561096039503781969437944659282824477808364848994153928759254749317446068630666593593440574638061207050212158815588811919983378192207) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_581497c4633dfcdb : q11EdgeS000G003082F01AtanShifted.hi = N3.frac (34758631396888637245834292570036618911033011971761103864284252416715393104041539879351896697895166879347088904099349605043759297085267207579729397058701076657) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F01AtanShifted_exact : atanS q11EdgeS000G003082F01AtanReduced = q11EdgeS000G003082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G003082F01AtanReduced q11EdgeS000G003082F01AtanRatio q11EdgeS000G003082F01AtanIndex q11EdgeS000G003082F01AtanSeries q11EdgeS000G003082F01AtanShifted
    q11EdgeS000G003082F01AtanIndex_exact q11EdgeS000G003082F01AtanRatio_exact q11EdgeS000G003082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F01AtanSeries.lo = N3.frac (34758631376800185324550882561096039503781969437944659282824477808364848994153928759254749317446068630666593593440574638061207050212158815588811919983378192207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93ebedab5e83c8b5
  have hBridge5 : q11EdgeS000G003082F01AtanSeries.hi = N3.frac (34758631396888637245834292570036618911033011971761103864284252416715393104041539879351896697895166879347088904099349605043759297085267207579729397058701076657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5b7aae786cdf82e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (34758631376800185324550882561096039503781969437944659282824477808364848994153928759254749317446068630666593593440574638061207050212158815588811919983378192207 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (34758631376800185324550882561096039503781969437944659282824477808364848994153928759254749317446068630666593593440574638061207050212158815588811919983378192207 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G003082F01AtanSeries.lo) = N3.frac (34758631376800185324550882561096039503781969437944659282824477808364848994153928759254749317446068630666593593440574638061207050212158815588811919983378192207) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (34758631396888637245834292570036618911033011971761103864284252416715393104041539879351896697895166879347088904099349605043759297085267207579729397058701076657 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (34758631396888637245834292570036618911033011971761103864284252416715393104041539879351896697895166879347088904099349605043759297085267207579729397058701076657 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G003082F01AtanSeries.hi) = N3.frac (34758631396888637245834292570036618911033011971761103864284252416715393104041539879351896697895166879347088904099349605043759297085267207579729397058701076657) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G003082F01AtanShifted.lo = N3.frac (34758631376800185324550882561096039503781969437944659282824477808364848994153928759254749317446068630666593593440574638061207050212158815588811919983378192207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b53a353b6f02019f
  have hBridge17 : q11EdgeS000G003082F01AtanShifted.hi = N3.frac (34758631396888637245834292570036618911033011971761103864284252416715393104041539879351896697895166879347088904099349605043759297085267207579729397058701076657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_581497c4633dfcdb
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (34758631376800185324550882561096039503781969437944659282824477808364848994153928759254749317446068630666593593440574638061207050212158815588811919983378192207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (34758631376800185324550882561096039503781969437944659282824477808364848994153928759254749317446068630666593593440574638061207050212158815588811919983378192207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G003082F01AtanSeries.lo) = q11EdgeS000G003082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (34758631396888637245834292570036618911033011971761103864284252416715393104041539879351896697895166879347088904099349605043759297085267207579729397058701076657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (34758631396888637245834292570036618911033011971761103864284252416715393104041539879351896697895166879347088904099349605043759297085267207579729397058701076657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G003082F01AtanSeries.hi) = q11EdgeS000G003082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G003082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2364508b501b6ea3 : q11EdgeS000G003082F01AtanPositive.lo = N3.frac (661090545389567020491770377762210366906725034275633976790802554110972961150402304572246422427772262100681595864014087720619470823068464950242544834363312119525880628124093651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c3e8d0d0b5e64344 : q11EdgeS000G003082F01AtanPositive.hi = N3.frac (661090545389950177306950600127900441125418240521800937658956733016448691471972148665945774183741479210117672477055010364665869112870702588633336106698760659103074549788013357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F01AtanPositive_exact : atanP q11EdgeS000G003082F01AtanMagnitude = q11EdgeS000G003082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G003082F01AtanMagnitude q11EdgeS000G003082F01AtanReduced q11EdgeS000G003082F01AtanShifted q11EdgeS000G003082F01AtanPositive
    q11EdgeS000G003082F01AtanReduced_exact q11EdgeS000G003082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F01AtanMagnitude = N3.frac (19532048635961796883021) (30737215850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt7 : (1 : Int) * 30737215850000000000 < (19532048635961796883021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19501311420111796883020 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G003082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G003082F01AtanShifted.lo = N3.frac (34758631376800185324550882561096039503781969437944659282824477808364848994153928759254749317446068630666593593440574638061207050212158815588811919983378192207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b53a353b6f02019f
  have hBridge24 : q11EdgeS000G003082F01AtanShifted.hi = N3.frac (34758631396888637245834292570036618911033011971761103864284252416715393104041539879351896697895166879347088904099349605043759297085267207579729397058701076657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_581497c4633dfcdb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (34758631396888637245834292570036618911033011971761103864284252416715393104041539879351896697895166879347088904099349605043759297085267207579729397058701076657 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (661090545389567020491770377762210366906725034275633976790802554110972961150402304572246422427772262100681595864014087720619470823068464950242544834363312119525880628124093651 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082F01AtanShifted.hi) = N3.frac (661090545389567020491770377762210366906725034275633976790802554110972961150402304572246422427772262100681595864014087720619470823068464950242544834363312119525880628124093651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (34758631376800185324550882561096039503781969437944659282824477808364848994153928759254749317446068630666593593440574638061207050212158815588811919983378192207 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (661090545389950177306950600127900441125418240521800937658956733016448691471972148665945774183741479210117672477055010364665869112870702588633336106698760659103074549788013357 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082F01AtanShifted.lo) = N3.frac (661090545389950177306950600127900441125418240521800937658956733016448691471972148665945774183741479210117672477055010364665869112870702588633336106698760659103074549788013357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G003082F01AtanPositive.lo = N3.frac (661090545389567020491770377762210366906725034275633976790802554110972961150402304572246422427772262100681595864014087720619470823068464950242544834363312119525880628124093651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2364508b501b6ea3
  have hBridge46 : q11EdgeS000G003082F01AtanPositive.hi = N3.frac (661090545389950177306950600127900441125418240521800937658956733016448691471972148665945774183741479210117672477055010364665869112870702588633336106698760659103074549788013357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c3e8d0d0b5e64344
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (661090545389567020491770377762210366906725034275633976790802554110972961150402304572246422427772262100681595864014087720619470823068464950242544834363312119525880628124093651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (661090545389567020491770377762210366906725034275633976790802554110972961150402304572246422427772262100681595864014087720619470823068464950242544834363312119525880628124093651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082F01AtanShifted.hi) = q11EdgeS000G003082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (661090545389950177306950600127900441125418240521800937658956733016448691471972148665945774183741479210117672477055010364665869112870702588633336106698760659103074549788013357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (661090545389950177306950600127900441125418240521800937658956733016448691471972148665945774183741479210117672477055010364665869112870702588633336106698760659103074549788013357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082F01AtanShifted.lo) = q11EdgeS000G003082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G003082F01AtanValue_exact : atanI q11EdgeS000G003082F01AtanArgument = q11EdgeS000G003082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G003082F01AtanArgument q11EdgeS000G003082F01AtanMagnitude q11EdgeS000G003082F01AtanPositive q11EdgeS000G003082F01AtanValue
    q11EdgeS000G003082F01AtanMagnitude_exact q11EdgeS000G003082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F01AtanArgument = N3.frac (19532048635961796883021) (30737215850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt7 : (0 : Int) * 30737215850000000000 ≤ (19532048635961796883021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19532048635961796883021 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G003082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082F01AtanPositive.lo = N3.frac (661090545389567020491770377762210366906725034275633976790802554110972961150402304572246422427772262100681595864014087720619470823068464950242544834363312119525880628124093651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2364508b501b6ea3
  have hBridge10 : q11EdgeS000G003082F01AtanPositive.hi = N3.frac (661090545389950177306950600127900441125418240521800937658956733016448691471972148665945774183741479210117672477055010364665869112870702588633336106698760659103074549788013357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c3e8d0d0b5e64344
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1725378546935 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (661090545389567020491770377762210366906725034275633976790802554110972961150402304572246422427772262100681595864014087720619470823068464950242544834363312119525880628124093651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 61917205075342728663237263844082552211453837757505786063596154577776324473895258128793857345270892225933576025089597757181941618863303451727657667888210788587535535676850176 rfl
  have hInt13 : (661090545389567020491770377762210366906725034275633976790802554110972961150402304572246422427772262100681595864014087720619470823068464950242544834363312119525880628124093651 : Int) * 1099511627776 < ((1725378546935 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 359368166160890730007460250137629458678827993568236652342903444496196095123386357084683003537072972799385540222127383381704319298592146634235723832864480411412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS000G003082F01AtanPositive.lo) = N3.frac (1725378546935) 1099511627776 := root129_rdn_cert (1725378546935 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1725378546937 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (661090545389950177306950600127900441125418240521800937658956733016448691471972148665945774183741479210117672477055010364665869112870702588633336106698760659103074549788013357 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 61917207391383550094074787583989148596697711246858716553438841035463108014527357677034825007337153424284185434225835508776567615640834419967417024737967203696921888300204031 rfl
  have hInt17 : (661090545389950177306950600127900441125418240521800937658956733016448691471972148665945774183741479210117672477055010364665869112870702588633336106698760659103074549788013357 : Int) * 1099511627776 ≤ (1725378546937 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 359368163844849908576622726397722862293584120078883721853060758038509311582754257536442035875006711601034930812991145630109693301814615665995964476014723996303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS000G003082F01AtanPositive.hi) = N3.frac (1725378546937) 1099511627776 := root129_rup_cert (1725378546937 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G003082F01AtanValue.lo = N3.frac (1725378546935) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G003082F01AtanValue.hi = N3.frac (1725378546937) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1725378546935 : Int) * 1099511627776 = (1725378546935 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G003082F01AtanPositive.lo) = q11EdgeS000G003082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1725378546937 : Int) * 1099511627776 = (1725378546937 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G003082F01AtanPositive.hi) = q11EdgeS000G003082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G003082F01 : EV := ⟨⟨((784034487997 : Rat) / 549755813888), ((1568068975999 : Rat) / 1099511627776)⟩, ⟨((93638035565 : Rat) / 68719476736), ((1498208569041 : Rat) / 1099511627776)⟩, ⟨((1725378546935 : Rat) / 1099511627776), ((1725378546937 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G003082F01AtU_exact : edge q11EdgeS000G003082F01U q11EdgeS000G003082Y = q11EdgeS000G003082F01 := by
  refine q11Edge082_exact q11EdgeS000G003082F01U q11EdgeS000G003082Y q11EdgeS000G003082F01LogArgument q11EdgeS000G003082F01AtanArgument q11EdgeS000G003082F01LogValue q11EdgeS000G003082F01AtanValue q11EdgeS000G003082F01
    q11EdgeS000G003082F01LogArgument_exact q11EdgeS000G003082F01AtanArgument_exact q11EdgeS000G003082F01LogValue_exact q11EdgeS000G003082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F01U = N3.frac (19532048635961796883021) (5000036031976438645000) := rfl
  have hBridge5 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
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
  have hInt17 : 0 < (5000036031976438645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000036031976438644999 rfl
  have hInt18 : (0 : Int) * 5000036031976438645000 ≤ (19532048635961796883021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19532048635961796883021 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G003082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000007206395287729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000007206395287728 rfl
  have hInt22 : (0 : Int) * 1000007206395287729 ≤ (6147443170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6147443170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G003082F01LogValue.lo = N3.frac (93638035565) (34359738368) := rfl
  have hBridge25 : q11EdgeS000G003082F01LogValue.hi = N3.frac (1498208569041) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (93638035565 : Int) * (68719476736 : Int) = (93638035565 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F01LogValue.lo) = N3.frac (93638035565) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1498208569041 : Int) * (1099511627776 : Int) = (1498208569041 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F01LogValue.hi) = N3.frac (1498208569041) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G003082F01AtanValue.lo = N3.frac (1725378546935) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G003082F01AtanValue.hi = N3.frac (1725378546937) (1099511627776) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((93638035565 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (24918558829 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F01LogValue.lo) - (1 : Rat)) = N3.frac (24918558829) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343599859778566627565208862720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19532048635961796883021 : Int) * (24918558829 : Int) * (343599859778566627565208862720000 : Int) = (486710502986103240626107619742409 : Int) * 5000036031976438645000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS000G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F01LogValue.lo) - (1 : Rat))) = N3.frac (486710502986103240626107619742409) (343599859778566627565208862720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6147443170000000 : Int) * (1725378546935 : Int) * (8589996494464165689130221568 : Int) = (82864582531406954562109375 : Int) * 1000007206395287729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G003082Y * q11EdgeS000G003082F01AtanValue.lo) = N3.frac (82864582531406954562109375) (8589996494464165689130221568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343599859778566627565208862720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343599859778566627565208862720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((486710502986103240626107619742409 : Int) * 8589996494464165689130221568 + (82864582531406954562109375 : Int) * 343599859778566627565208862720000) * (343599859778566627565208862720000 : Int) = (490025086287359518808591994742409 : Int) * 343599859778566627565208862720000 * 8589996494464165689130221568 := rfl
  have hBridge57 : ((q11EdgeS000G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F01AtanValue.lo)) = N3.frac (490025086287359518808591994742409) (343599859778566627565208862720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1498208569041 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (398696941265 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F01LogValue.hi) - (1 : Rat)) = N3.frac (398696941265) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1099519551291413208208668360704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19532048635961796883021 : Int) * (398696941265 : Int) * (1099519551291413208208668360704000 : Int) = (1557473609559436779730736742552313 : Int) * 5000036031976438645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F01LogValue.hi) - (1 : Rat))) = N3.frac (1557473609559436779730736742552313) (1099519551291413208208668360704000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6147443170000000 : Int) * (1725378546937 : Int) * (8589996494464165689130221568 : Int) = (82864582531503008361640625 : Int) * 1000007206395287729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G003082Y * q11EdgeS000G003082F01AtanValue.hi) = N3.frac (82864582531503008361640625) (8589996494464165689130221568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1099519551291413208208668360704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1099519551291413208208668360704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1557473609559436779730736742552313 : Int) * 8589996494464165689130221568 + (82864582531503008361640625 : Int) * 1099519551291413208208668360704000) * (1099519551291413208208668360704000 : Int) = (1568080276123469164801026742552313 : Int) * 1099519551291413208208668360704000 * 8589996494464165689130221568 := rfl
  have hBridge77 : ((q11EdgeS000G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F01AtanValue.hi)) = N3.frac (1568080276123469164801026742552313) (1099519551291413208208668360704000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343599859778566627565208862720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1568068975994 : Int) * 343599859778566627565208862720000 ≤ (490025086287359518808591994742409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230561742884037487785231865872384 rfl
  have hInt80 : (490025086287359518808591994742409 : Int) * 1099511627776 < ((1568068975994 : Int)+1) * 343599859778566627565208862720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113038116894529139779976996847615 rfl
  have hBridge81 : (rdn ((q11EdgeS000G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F01AtanValue.lo))) = N3.frac (1568068975994) 1099511627776 := root129_rdn_cert (1568068975994 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1099519551291413208208668360704000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1568068975999 : Int)-1) * 1099519551291413208208668360704000 < (1568080276123469164801026742552313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 648380660461552583497969081253887 rfl
  have hInt84 : (1568080276123469164801026742552313 : Int) * 1099511627776 ≤ (1568068975999 : Int) * 1099519551291413208208668360704000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 451138890829860624710699279450112 rfl
  have hBridge85 : (rup ((q11EdgeS000G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F01AtanValue.hi))) = N3.frac (1568068975999) 1099511627776 := root129_rup_cert (1568068975999 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G003082F01.g.lo = N3.frac (784034487997) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1568068975994 : Int) * 549755813888 = (784034487997 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F01AtanValue.lo))) = q11EdgeS000G003082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G003082F01.g.hi = N3.frac (1568068975999) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1568068975999 : Int) * 1099511627776 = (1568068975999 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F01AtanValue.hi))) = q11EdgeS000G003082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G003082F01.l.lo = N3.frac (93638035565) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (93638035565 : Int) * 68719476736 = (93638035565 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F01LogValue.lo) = q11EdgeS000G003082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G003082F01.l.hi = N3.frac (1498208569041) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1498208569041 : Int) * 1099511627776 = (1498208569041 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F01LogValue.hi) = q11EdgeS000G003082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G003082F01.a.lo = N3.frac (1725378546935) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1725378546935 : Int) * 1099511627776 = (1725378546935 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G003082F01AtanValue.lo = q11EdgeS000G003082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G003082F01.a.hi = N3.frac (1725378546937) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1725378546937 : Int) * 1099511627776 = (1725378546937 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G003082F01AtanValue.hi = q11EdgeS000G003082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G003082F01_exact : edge (q11EdgeS000G003082X + frequencyEdge 1) q11EdgeS000G003082Y = q11EdgeS000G003082F01 := by
  rw [q11EdgeS000G003082F01U_exact]
  exact q11EdgeS000G003082F01AtU_exact

end Li2Lean.P0.Q11Data
end
