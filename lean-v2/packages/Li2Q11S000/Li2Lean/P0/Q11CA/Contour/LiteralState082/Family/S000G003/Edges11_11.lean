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
def q11EdgeS000G003082F02U : Rat := ((24532084667938235528021 : Rat) / 5000036031976438645000)
def q11EdgeS000G003082F02LogArgument : Rat := ((601824122931328457203100031814054844676176441 : Rat) / 25000360321062689776075068417449436025000000)
def q11EdgeS000G003082F02AtanArgument : Rat := ((24532084667938235528021 : Rat) / 30737215850000000000)
theorem q11EdgeS000G003082F02U_exact : q11EdgeS000G003082X + frequencyEdge 2 = q11EdgeS000G003082F02U := by
  have hBridge1 : q11EdgeS000G003082X = N3.frac (12031994587997138915521) (5000036031976438645000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031994587997138915521 : Int) * 2 + (5 : Int) * 5000036031976438645000) * (5000036031976438645000 : Int) = (24532084667938235528021 : Int) * 5000036031976438645000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G003082X + frequencyEdge 2) = N3.frac (24532084667938235528021) (5000036031976438645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G003082F02U = N3.frac (24532084667938235528021) (5000036031976438645000) := rfl
  have hInt9 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24532084667938235528021 : Int) * 5000036031976438645000 = (24532084667938235528021 : Int) * 5000036031976438645000 := rfl
  have hBridge12 : (q11EdgeS000G003082X + frequencyEdge 2) = q11EdgeS000G003082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G003082F02LogArgument_exact : q11EdgeS000G003082F02U ^ 2 + q11EdgeS000G003082Y ^ 2 = q11EdgeS000G003082F02LogArgument := by
  have hBridge1 : q11EdgeS000G003082F02U = N3.frac (24532084667938235528021) (5000036031976438645000) := rfl
  have hInt2 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24532084667938235528021 : Int) * (24532084667938235528021 : Int) * (25000360321062689776075068417449436025000000 : Int) = (601823178154890247711877531814054844676176441 : Int) * 5000036031976438645000 * 5000036031976438645000 := rfl
  have hBridge6 : (q11EdgeS000G003082F02U * q11EdgeS000G003082F02U) = N3.frac (601823178154890247711877531814054844676176441) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F02U ^ 2) = (q11EdgeS000G003082F02U * q11EdgeS000G003082F02U) := pow_two q11EdgeS000G003082F02U
  have hBridge8 : (q11EdgeS000G003082F02U ^ 2) = N3.frac (601823178154890247711877531814054844676176441) (25000360321062689776075068417449436025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((601823178154890247711877531814054844676176441 : Int) * 1000014412842507591043002736697977441 + (37791057528379648900000000000000 : Int) * 25000360321062689776075068417449436025000000) * (25000360321062689776075068417449436025000000 : Int) = (601824122931328457203100031814054844676176441 : Int) * 25000360321062689776075068417449436025000000 * 1000014412842507591043002736697977441 := rfl
  have hBridge21 : ((q11EdgeS000G003082F02U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = N3.frac (601824122931328457203100031814054844676176441) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G003082F02LogArgument = N3.frac (601824122931328457203100031814054844676176441) (25000360321062689776075068417449436025000000) := rfl
  have hInt23 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (601824122931328457203100031814054844676176441 : Int) * 25000360321062689776075068417449436025000000 = (601824122931328457203100031814054844676176441 : Int) * 25000360321062689776075068417449436025000000 := rfl
  have hBridge26 : ((q11EdgeS000G003082F02U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = q11EdgeS000G003082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G003082F02AtanArgument_exact : q11EdgeS000G003082F02U / q11EdgeS000G003082Y = q11EdgeS000G003082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G003082F02U = N3.frac (24532084667938235528021) (5000036031976438645000) := rfl
  have hBridge2 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6147443170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24532084667938235528021 : Int) * 1000007206395287729 * (30737215850000000000 : Int) = (24532084667938235528021 : Int) * 5000036031976438645000 * (6147443170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G003082F02U / q11EdgeS000G003082Y) = N3.frac (24532084667938235528021) (30737215850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G003082F02AtanArgument = N3.frac (24532084667938235528021) (30737215850000000000) := rfl
  have hInt10 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24532084667938235528021 : Int) * 30737215850000000000 = (24532084667938235528021 : Int) * 30737215850000000000 := rfl
  have hBridge13 : (q11EdgeS000G003082F02U / q11EdgeS000G003082Y) = q11EdgeS000G003082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G003082F02LogK : Int := 5
def q11EdgeS000G003082F02LogDown : Rat := ((206782213755 : Rat) / 274877906944)
def q11EdgeS000G003082F02LogUp : Rat := ((827128855021 : Rat) / 1099511627776)
def q11EdgeS000G003082F02LogY : Rat := ((-68095693189 : Rat) / 481660120699)
theorem q11EdgeS000G003082F02LogK_exact : logRed q11EdgeS000G003082F02LogArgument = q11EdgeS000G003082F02LogK := by
  have hBridge1 : q11EdgeS000G003082F02LogArgument = N3.frac (601824122931328457203100031814054844676176441) (25000360321062689776075068417449436025000000) := rfl
  have hInt2 : (25000360321062689776075068417449436025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1614991768898210635373395049659125355526839 : Int) * 601824122931328457203100031814054844676176441 + (38877079865109961752424268352930082269716067 : Int) * 25000360321062689776075068417449436025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G003082F02LogArgument.num = (601824122931328457203100031814054844676176441 : Int) ∧ q11EdgeS000G003082F02LogArgument.den = (25000360321062689776075068417449436025000000 : Nat) := N3.canonical hInt2 (-1614991768898210635373395049659125355526839) (38877079865109961752424268352930082269716067) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 601824122931328457203100031814054844676176441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (601824122931328457203100031814054844676176441 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 601824122931328457203100031814054844676176441 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (601824122931328457203100031814054844676176441 : Int) * 1 * (400005765137003036417201094679190976400000000 : Int) = (601824122931328457203100031814054844676176441 : Int) * 25000360321062689776075068417449436025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G003082F02LogArgument / pow2z (4 : Int)) = N3.frac (601824122931328457203100031814054844676176441) (400005765137003036417201094679190976400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (400005765137003036417201094679190976400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400005765137003036417201094679190976399999999 rfl
  have hInt41 : (4 : Int) * 400005765137003036417201094679190976400000000 < (601824122931328457203100031814054844676176441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205449308245973225940495716725400628428529322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G003082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G003082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G003082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 601824122931328457203100031814054844676176441 : Int) - (Nat.log2 25000360321062689776075068417449436025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G003082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G003082F02LogDown_exact : rdn (q11EdgeS000G003082F02LogArgument / pow2z q11EdgeS000G003082F02LogK) = q11EdgeS000G003082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G003082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G003082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F02LogArgument = N3.frac (601824122931328457203100031814054844676176441) (25000360321062689776075068417449436025000000) := rfl
  have hInt10 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800011530274006072834402189358381952800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601824122931328457203100031814054844676176441 : Int) * 1 * (800011530274006072834402189358381952800000000 : Int) = (601824122931328457203100031814054844676176441 : Int) * 25000360321062689776075068417449436025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F02LogArgument / pow2z q11EdgeS000G003082F02LogK) = N3.frac (601824122931328457203100031814054844676176441) (800011530274006072834402189358381952800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800011530274006072834402189358381952800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (827128855020 : Int) * 800011530274006072834402189358381952800000000 ≤ (601824122931328457203100031814054844676176441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751770753445459263049135365545923195692425216 rfl
  have hInt18 : (601824122931328457203100031814054844676176441 : Int) * 1099511627776 < ((827128855020 : Int)+1) * 800011530274006072834402189358381952800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48240776828546809785266823812458757107574783 rfl
  have hBridge19 : (rdn (q11EdgeS000G003082F02LogArgument / pow2z q11EdgeS000G003082F02LogK)) = N3.frac (827128855020) 1099511627776 := root129_rdn_cert (827128855020 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082F02LogDown = N3.frac (206782213755) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827128855020 : Int) * 274877906944 = (206782213755 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G003082F02LogArgument / pow2z q11EdgeS000G003082F02LogK)) = q11EdgeS000G003082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082F02LogUp_exact : rup (q11EdgeS000G003082F02LogArgument / pow2z q11EdgeS000G003082F02LogK) = q11EdgeS000G003082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G003082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G003082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F02LogArgument = N3.frac (601824122931328457203100031814054844676176441) (25000360321062689776075068417449436025000000) := rfl
  have hInt10 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800011530274006072834402189358381952800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601824122931328457203100031814054844676176441 : Int) * 1 * (800011530274006072834402189358381952800000000 : Int) = (601824122931328457203100031814054844676176441 : Int) * 25000360321062689776075068417449436025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F02LogArgument / pow2z q11EdgeS000G003082F02LogK) = N3.frac (601824122931328457203100031814054844676176441) (800011530274006072834402189358381952800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800011530274006072834402189358381952800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((827128855021 : Int)-1) * 800011530274006072834402189358381952800000000 < (601824122931328457203100031814054844676176441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751770753445459263049135365545923195692425215 rfl
  have hInt18 : (601824122931328457203100031814054844676176441 : Int) * 1099511627776 ≤ (827128855021 : Int) * 800011530274006072834402189358381952800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48240776828546809785266823812458757107574784 rfl
  have hBridge19 : (rup (q11EdgeS000G003082F02LogArgument / pow2z q11EdgeS000G003082F02LogK)) = N3.frac (827128855021) 1099511627776 := root129_rup_cert (827128855021 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082F02LogUp = N3.frac (827128855021) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827128855021 : Int) * 1099511627776 = (827128855021 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G003082F02LogArgument / pow2z q11EdgeS000G003082F02LogK)) = q11EdgeS000G003082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082F02LogY_exact : logCoordinate q11EdgeS000G003082F02LogDown = q11EdgeS000G003082F02LogY := by
  have hBridge1 : q11EdgeS000G003082F02LogDown = N3.frac (206782213755) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((206782213755 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-68095693189 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G003082F02LogDown - (1 : Rat)) = N3.frac (-68095693189) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((206782213755 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (481660120699 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G003082F02LogDown + (1 : Rat)) = N3.frac (481660120699) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-68095693189 : Int) * 274877906944 * (481660120699 : Int) = (-68095693189 : Int) * 274877906944 * (481660120699 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G003082F02LogDown - (1 : Rat)) / (q11EdgeS000G003082F02LogDown + (1 : Rat))) = N3.frac (-68095693189) (481660120699) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G003082F02LogDown = ((q11EdgeS000G003082F02LogDown - (1 : Rat)) / (q11EdgeS000G003082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G003082F02LogDown = N3.frac (-68095693189) (481660120699) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G003082F02LogY = N3.frac (-68095693189) (481660120699) := rfl
  have hInt23 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-68095693189 : Int) * 481660120699 = (-68095693189 : Int) * 481660120699 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G003082F02LogDown = q11EdgeS000G003082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G003082F02LogH0 : Rat := ((2344385336853821581359847125738797638154062804653331519858426076897637338613102946474764239053589141569635517343614383628 : Rat) / 2328681755320397185940668286808247332477070406306335079302004607215049853909061742892479051147698097070455322194220998465)
def q11EdgeS000G003082F02LogH1 : Rat := ((3386565059993437817652977502248780124045543812526928354207512481658945118918449115864182813296003 : Rat) / 10037574005036863754216124275045999216247308853477436400620161150541110370879508908296939633999465)
def q11EdgeS000G003082F02LogH2 : Rat := ((8778704468755830762048074925976373765243238123442560205900626266264699488 : Rat) / 43266063160583941820642642455338726035257150454876594601112885990958400465)
def q11EdgeS000G003082F02LogH3 : Rat := ((5412603085119409066235907450116393844177839241599 : Rat) / 37298897531939322942645080521304967336103630840293)
def q11EdgeS000G003082F02LogH4 : Rat := ((2593694401467541519642100 : Rat) / 22967650715305749576611499)
def q11EdgeS000G003082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082F02LogP1 : Rat := ((4637023430890420989721 : Rat) / 231996471871775248248601)
def q11EdgeS000G003082F02LogP2 : Rat := ((21501986298626770884592981864995725187657841 : Rat) / 53822362960951403957640808833051900917898457201)
def q11EdgeS000G003082F02LogP3 : Rat := ((99705214277417133338090113715795864127490653567243053237126052361 : Rat) / 12486598314742840352277818890429646763421977043254428456309635206625801)
def q11EdgeS000G003082F02LogP4 : Rat := ((462335414786333382749400112477974606618975057944917786238812549350127490674915288781281 : Rat) / 2896846754700393579860353326131601505410478745592333737552716060762225215261041531976028754401)
def q11EdgeS000G003082F02LogP5 : Rat := ((2143860151294669497217242168417386366108887297315364832847032386239312232002824382948304412118292755918212601 : Rat) / 672058226643693271555748423321283501436383955643963947850506380148643536481691700690470144631370302184835590820843001)
def q11EdgeS000G003082F02LogP6 : Rat := ((9941129754105665370441884148159192825957813665215449907839314721684352714435641228684876494897079771409184296411760974311713674321 : Rat) / 155915137473738740777198570622644590092316030639526547247869673854949103779961963161434098527198926057045728978158846997568714479491638891601)
theorem q11EdgeS000G003082F02LogH6_exact : hsum (q11EdgeS000G003082F02LogY ^ 2) 6 0 = q11EdgeS000G003082F02LogH6 := by
  have hBridge1 : q11EdgeS000G003082F02LogY = N3.frac (-68095693189) (481660120699) := rfl
  have hInt2 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68095693189 : Int) * (-68095693189 : Int) * (231996471871775248248601 : Int) = (4637023430890420989721 : Int) * 481660120699 * 481660120699 := rfl
  have hBridge6 : (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) = N3.frac (4637023430890420989721) (231996471871775248248601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F02LogY ^ 2) = (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) := pow_two q11EdgeS000G003082F02LogY
  have hBridge8 : (q11EdgeS000G003082F02LogY ^ 2) = N3.frac (4637023430890420989721) (231996471871775248248601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G003082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G003082F02LogH5_exact : hsum (q11EdgeS000G003082F02LogY ^ 2) 5 1 = q11EdgeS000G003082F02LogH5 := by
  have hBridge1 : q11EdgeS000G003082F02LogY = N3.frac (-68095693189) (481660120699) := rfl
  have hInt2 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68095693189 : Int) * (-68095693189 : Int) * (231996471871775248248601 : Int) = (4637023430890420989721 : Int) * 481660120699 * 481660120699 := rfl
  have hBridge6 : (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) = N3.frac (4637023430890420989721) (231996471871775248248601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F02LogY ^ 2) = (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) := pow_two q11EdgeS000G003082F02LogY
  have hBridge8 : (q11EdgeS000G003082F02LogY ^ 2) = N3.frac (4637023430890420989721) (231996471871775248248601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4637023430890420989721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 231996471871775248248601 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G003082F02LogY ^ 2) * q11EdgeS000G003082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082F02LogY ^ 2) * q11EdgeS000G003082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082F02LogY ^ 2) * q11EdgeS000G003082F02LogH6)) = q11EdgeS000G003082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F02LogY ^ 2) 5 0 q11EdgeS000G003082F02LogH6 q11EdgeS000G003082F02LogH5 q11EdgeS000G003082F02LogH6_exact hBridge32
theorem q11EdgeS000G003082F02LogH4_exact : hsum (q11EdgeS000G003082F02LogY ^ 2) 4 2 = q11EdgeS000G003082F02LogH4 := by
  have hBridge1 : q11EdgeS000G003082F02LogY = N3.frac (-68095693189) (481660120699) := rfl
  have hInt2 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68095693189 : Int) * (-68095693189 : Int) * (231996471871775248248601 : Int) = (4637023430890420989721 : Int) * 481660120699 * 481660120699 := rfl
  have hBridge6 : (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) = N3.frac (4637023430890420989721) (231996471871775248248601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F02LogY ^ 2) = (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) := pow_two q11EdgeS000G003082F02LogY
  have hBridge8 : (q11EdgeS000G003082F02LogY ^ 2) = N3.frac (4637023430890420989721) (231996471871775248248601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F02LogH4 = N3.frac (2593694401467541519642100) (22967650715305749576611499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2551961190589527730734611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4637023430890420989721 : Int) * (1 : Int) * (2551961190589527730734611 : Int) = (4637023430890420989721 : Int) * 231996471871775248248601 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G003082F02LogY ^ 2) * q11EdgeS000G003082F02LogH5) = N3.frac (4637023430890420989721) (2551961190589527730734611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2551961190589527730734611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22967650715305749576611499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2551961190589527730734611 + (4637023430890420989721 : Int) * 9) * (22967650715305749576611499 : Int) = (2593694401467541519642100 : Int) * 9 * 2551961190589527730734611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082F02LogY ^ 2) * q11EdgeS000G003082F02LogH5)) = N3.frac (2593694401467541519642100) (22967650715305749576611499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22967650715305749576611499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22967650715305749576611499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2593694401467541519642100 : Int) * 22967650715305749576611499 = (2593694401467541519642100 : Int) * 22967650715305749576611499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082F02LogY ^ 2) * q11EdgeS000G003082F02LogH5)) = q11EdgeS000G003082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F02LogY ^ 2) 4 1 q11EdgeS000G003082F02LogH5 q11EdgeS000G003082F02LogH4 q11EdgeS000G003082F02LogH5_exact hBridge32
theorem q11EdgeS000G003082F02LogH3_exact : hsum (q11EdgeS000G003082F02LogY ^ 2) 3 3 = q11EdgeS000G003082F02LogH3 := by
  have hBridge1 : q11EdgeS000G003082F02LogY = N3.frac (-68095693189) (481660120699) := rfl
  have hInt2 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68095693189 : Int) * (-68095693189 : Int) * (231996471871775248248601 : Int) = (4637023430890420989721 : Int) * 481660120699 * 481660120699 := rfl
  have hBridge6 : (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) = N3.frac (4637023430890420989721) (231996471871775248248601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F02LogY ^ 2) = (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) := pow_two q11EdgeS000G003082F02LogY
  have hBridge8 : (q11EdgeS000G003082F02LogY ^ 2) = N3.frac (4637023430890420989721) (231996471871775248248601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F02LogH3 = N3.frac (5412603085119409066235907450116393844177839241599) (37298897531939322942645080521304967336103630840293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F02LogH4 = N3.frac (2593694401467541519642100) (22967650715305749576611499) := rfl
  have hInt19 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22967650715305749576611499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5328413933134188991806440074472138190871947262899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4637023430890420989721 : Int) * (2593694401467541519642100 : Int) * (5328413933134188991806440074472138190871947262899 : Int) = (12027021712174296347066767949179379043698854100 : Int) * 231996471871775248248601 * 22967650715305749576611499 := rfl
  have hBridge23 : ((q11EdgeS000G003082F02LogY ^ 2) * q11EdgeS000G003082F02LogH4) = N3.frac (12027021712174296347066767949179379043698854100) (5328413933134188991806440074472138190871947262899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5328413933134188991806440074472138190871947262899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37298897531939322942645080521304967336103630840293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5328413933134188991806440074472138190871947262899 + (12027021712174296347066767949179379043698854100 : Int) * 7) * (37298897531939322942645080521304967336103630840293 : Int) = (5412603085119409066235907450116393844177839241599 : Int) * 7 * 5328413933134188991806440074472138190871947262899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082F02LogY ^ 2) * q11EdgeS000G003082F02LogH4)) = N3.frac (5412603085119409066235907450116393844177839241599) (37298897531939322942645080521304967336103630840293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37298897531939322942645080521304967336103630840293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37298897531939322942645080521304967336103630840293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5412603085119409066235907450116393844177839241599 : Int) * 37298897531939322942645080521304967336103630840293 = (5412603085119409066235907450116393844177839241599 : Int) * 37298897531939322942645080521304967336103630840293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082F02LogY ^ 2) * q11EdgeS000G003082F02LogH4)) = q11EdgeS000G003082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F02LogY ^ 2) 3 2 q11EdgeS000G003082F02LogH4 q11EdgeS000G003082F02LogH3 q11EdgeS000G003082F02LogH4_exact hBridge32
theorem q11EdgeS000G003082F02LogH2_exact : hsum (q11EdgeS000G003082F02LogY ^ 2) 2 4 = q11EdgeS000G003082F02LogH2 := by
  have hBridge1 : q11EdgeS000G003082F02LogY = N3.frac (-68095693189) (481660120699) := rfl
  have hInt2 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68095693189 : Int) * (-68095693189 : Int) * (231996471871775248248601 : Int) = (4637023430890420989721 : Int) * 481660120699 * 481660120699 := rfl
  have hBridge6 : (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) = N3.frac (4637023430890420989721) (231996471871775248248601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F02LogY ^ 2) = (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) := pow_two q11EdgeS000G003082F02LogY
  have hBridge8 : (q11EdgeS000G003082F02LogY ^ 2) = N3.frac (4637023430890420989721) (231996471871775248248601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F02LogH2 = N3.frac (8778704468755830762048074925976373765243238123442560205900626266264699488) (43266063160583941820642642455338726035257150454876594601112885990958400465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F02LogH3 = N3.frac (5412603085119409066235907450116393844177839241599) (37298897531939322942645080521304967336103630840293) := rfl
  have hInt19 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37298897531939322942645080521304967336103630840293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8653212632116788364128528491067745207051430090975318920222577198191680093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4637023430890420989721 : Int) * (5412603085119409066235907450116393844177839241599 : Int) * (8653212632116788364128528491067745207051430090975318920222577198191680093 : Int) = (25098367327808479583909286981725711638361606493448257135609813614603879 : Int) * 231996471871775248248601 * 37298897531939322942645080521304967336103630840293 := rfl
  have hBridge23 : ((q11EdgeS000G003082F02LogY ^ 2) * q11EdgeS000G003082F02LogH3) = N3.frac (25098367327808479583909286981725711638361606493448257135609813614603879) (8653212632116788364128528491067745207051430090975318920222577198191680093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8653212632116788364128528491067745207051430090975318920222577198191680093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43266063160583941820642642455338726035257150454876594601112885990958400465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8653212632116788364128528491067745207051430090975318920222577198191680093 + (25098367327808479583909286981725711638361606493448257135609813614603879 : Int) * 5) * (43266063160583941820642642455338726035257150454876594601112885990958400465 : Int) = (8778704468755830762048074925976373765243238123442560205900626266264699488 : Int) * 5 * 8653212632116788364128528491067745207051430090975318920222577198191680093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082F02LogY ^ 2) * q11EdgeS000G003082F02LogH3)) = N3.frac (8778704468755830762048074925976373765243238123442560205900626266264699488) (43266063160583941820642642455338726035257150454876594601112885990958400465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43266063160583941820642642455338726035257150454876594601112885990958400465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43266063160583941820642642455338726035257150454876594601112885990958400465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8778704468755830762048074925976373765243238123442560205900626266264699488 : Int) * 43266063160583941820642642455338726035257150454876594601112885990958400465 = (8778704468755830762048074925976373765243238123442560205900626266264699488 : Int) * 43266063160583941820642642455338726035257150454876594601112885990958400465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082F02LogY ^ 2) * q11EdgeS000G003082F02LogH3)) = q11EdgeS000G003082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F02LogY ^ 2) 2 3 q11EdgeS000G003082F02LogH3 q11EdgeS000G003082F02LogH2 q11EdgeS000G003082F02LogH3_exact hBridge32
theorem q11EdgeS000G003082F02LogH1_exact : hsum (q11EdgeS000G003082F02LogY ^ 2) 1 5 = q11EdgeS000G003082F02LogH1 := by
  have hBridge1 : q11EdgeS000G003082F02LogY = N3.frac (-68095693189) (481660120699) := rfl
  have hInt2 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68095693189 : Int) * (-68095693189 : Int) * (231996471871775248248601 : Int) = (4637023430890420989721 : Int) * 481660120699 * 481660120699 := rfl
  have hBridge6 : (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) = N3.frac (4637023430890420989721) (231996471871775248248601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F02LogY ^ 2) = (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) := pow_two q11EdgeS000G003082F02LogY
  have hBridge8 : (q11EdgeS000G003082F02LogY ^ 2) = N3.frac (4637023430890420989721) (231996471871775248248601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F02LogH1 = N3.frac (3386565059993437817652977502248780124045543812526928354207512481658945118918449115864182813296003) (10037574005036863754216124275045999216247308853477436400620161150541110370879508908296939633999465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F02LogH2 = N3.frac (8778704468755830762048074925976373765243238123442560205900626266264699488) (43266063160583941820642642455338726035257150454876594601112885990958400465) := rfl
  have hInt19 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43266063160583941820642642455338726035257150454876594601112885990958400465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10037574005036863754216124275045999216247308853477436400620161150541110370879508908296939633999465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4637023430890420989721 : Int) * (8778704468755830762048074925976373765243238123442560205900626266264699488 : Int) * (10037574005036863754216124275045999216247308853477436400620161150541110370879508908296939633999465 : Int) = (40707058314483232914269410566780385296440861367782887334125431478574995291946146431869601962848 : Int) * 231996471871775248248601 * 43266063160583941820642642455338726035257150454876594601112885990958400465 := rfl
  have hBridge23 : ((q11EdgeS000G003082F02LogY ^ 2) * q11EdgeS000G003082F02LogH2) = N3.frac (40707058314483232914269410566780385296440861367782887334125431478574995291946146431869601962848) (10037574005036863754216124275045999216247308853477436400620161150541110370879508908296939633999465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10037574005036863754216124275045999216247308853477436400620161150541110370879508908296939633999465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10037574005036863754216124275045999216247308853477436400620161150541110370879508908296939633999465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10037574005036863754216124275045999216247308853477436400620161150541110370879508908296939633999465 + (40707058314483232914269410566780385296440861367782887334125431478574995291946146431869601962848 : Int) * 3) * (10037574005036863754216124275045999216247308853477436400620161150541110370879508908296939633999465 : Int) = (3386565059993437817652977502248780124045543812526928354207512481658945118918449115864182813296003 : Int) * 3 * 10037574005036863754216124275045999216247308853477436400620161150541110370879508908296939633999465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082F02LogY ^ 2) * q11EdgeS000G003082F02LogH2)) = N3.frac (3386565059993437817652977502248780124045543812526928354207512481658945118918449115864182813296003) (10037574005036863754216124275045999216247308853477436400620161150541110370879508908296939633999465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10037574005036863754216124275045999216247308853477436400620161150541110370879508908296939633999465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10037574005036863754216124275045999216247308853477436400620161150541110370879508908296939633999465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3386565059993437817652977502248780124045543812526928354207512481658945118918449115864182813296003 : Int) * 10037574005036863754216124275045999216247308853477436400620161150541110370879508908296939633999465 = (3386565059993437817652977502248780124045543812526928354207512481658945118918449115864182813296003 : Int) * 10037574005036863754216124275045999216247308853477436400620161150541110370879508908296939633999465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082F02LogY ^ 2) * q11EdgeS000G003082F02LogH2)) = q11EdgeS000G003082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F02LogY ^ 2) 1 4 q11EdgeS000G003082F02LogH2 q11EdgeS000G003082F02LogH1 q11EdgeS000G003082F02LogH2_exact hBridge32
theorem q11EdgeS000G003082F02LogH0_exact : hsum (q11EdgeS000G003082F02LogY ^ 2) 0 6 = q11EdgeS000G003082F02LogH0 := by
  have hBridge1 : q11EdgeS000G003082F02LogY = N3.frac (-68095693189) (481660120699) := rfl
  have hInt2 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68095693189 : Int) * (-68095693189 : Int) * (231996471871775248248601 : Int) = (4637023430890420989721 : Int) * 481660120699 * 481660120699 := rfl
  have hBridge6 : (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) = N3.frac (4637023430890420989721) (231996471871775248248601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F02LogY ^ 2) = (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) := pow_two q11EdgeS000G003082F02LogY
  have hBridge8 : (q11EdgeS000G003082F02LogY ^ 2) = N3.frac (4637023430890420989721) (231996471871775248248601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F02LogH0 = N3.frac (2344385336853821581359847125738797638154062804653331519858426076897637338613102946474764239053589141569635517343614383628) (2328681755320397185940668286808247332477070406306335079302004607215049853909061742892479051147698097070455322194220998465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F02LogH1 = N3.frac (3386565059993437817652977502248780124045543812526928354207512481658945118918449115864182813296003) (10037574005036863754216124275045999216247308853477436400620161150541110370879508908296939633999465) := rfl
  have hInt19 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10037574005036863754216124275045999216247308853477436400620161150541110370879508908296939633999465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2328681755320397185940668286808247332477070406306335079302004607215049853909061742892479051147698097070455322194220998465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4637023430890420989721 : Int) * (3386565059993437817652977502248780124045543812526928354207512481658945118918449115864182813296003 : Int) * (2328681755320397185940668286808247332477070406306335079302004607215049853909061742892479051147698097070455322194220998465 : Int) = (15703581533424395419178838930550305676992398346996440556421469682587484704041203582285187905891044499180195149393385163 : Int) * 231996471871775248248601 * 10037574005036863754216124275045999216247308853477436400620161150541110370879508908296939633999465 := rfl
  have hBridge23 : ((q11EdgeS000G003082F02LogY ^ 2) * q11EdgeS000G003082F02LogH1) = N3.frac (15703581533424395419178838930550305676992398346996440556421469682587484704041203582285187905891044499180195149393385163) (2328681755320397185940668286808247332477070406306335079302004607215049853909061742892479051147698097070455322194220998465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2328681755320397185940668286808247332477070406306335079302004607215049853909061742892479051147698097070455322194220998465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2328681755320397185940668286808247332477070406306335079302004607215049853909061742892479051147698097070455322194220998465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2328681755320397185940668286808247332477070406306335079302004607215049853909061742892479051147698097070455322194220998465 + (15703581533424395419178838930550305676992398346996440556421469682587484704041203582285187905891044499180195149393385163 : Int) * 1) * (2328681755320397185940668286808247332477070406306335079302004607215049853909061742892479051147698097070455322194220998465 : Int) = (2344385336853821581359847125738797638154062804653331519858426076897637338613102946474764239053589141569635517343614383628 : Int) * 1 * 2328681755320397185940668286808247332477070406306335079302004607215049853909061742892479051147698097070455322194220998465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082F02LogY ^ 2) * q11EdgeS000G003082F02LogH1)) = N3.frac (2344385336853821581359847125738797638154062804653331519858426076897637338613102946474764239053589141569635517343614383628) (2328681755320397185940668286808247332477070406306335079302004607215049853909061742892479051147698097070455322194220998465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2328681755320397185940668286808247332477070406306335079302004607215049853909061742892479051147698097070455322194220998465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2328681755320397185940668286808247332477070406306335079302004607215049853909061742892479051147698097070455322194220998465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2344385336853821581359847125738797638154062804653331519858426076897637338613102946474764239053589141569635517343614383628 : Int) * 2328681755320397185940668286808247332477070406306335079302004607215049853909061742892479051147698097070455322194220998465 = (2344385336853821581359847125738797638154062804653331519858426076897637338613102946474764239053589141569635517343614383628 : Int) * 2328681755320397185940668286808247332477070406306335079302004607215049853909061742892479051147698097070455322194220998465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082F02LogY ^ 2) * q11EdgeS000G003082F02LogH1)) = q11EdgeS000G003082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F02LogY ^ 2) 0 5 q11EdgeS000G003082F02LogH1 q11EdgeS000G003082F02LogH0 q11EdgeS000G003082F02LogH1_exact hBridge32
theorem q11EdgeS000G003082F02LogP0_exact : (q11EdgeS000G003082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G003082F02LogP0 := by
  have hBridge1 : q11EdgeS000G003082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G003082F02LogP1_exact : (q11EdgeS000G003082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G003082F02LogP1 := by
  have hBridge1 : q11EdgeS000G003082F02LogP1 = N3.frac (4637023430890420989721) (231996471871775248248601) := rfl
  have hBridge2 : q11EdgeS000G003082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082F02LogY = N3.frac (-68095693189) (481660120699) := rfl
  have hInt4 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68095693189 : Int) * (-68095693189 : Int) * (231996471871775248248601 : Int) = (4637023430890420989721 : Int) * 481660120699 * 481660120699 := rfl
  have hBridge8 : (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) = N3.frac (4637023430890420989721) (231996471871775248248601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F02LogY ^ 2) = (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) := pow_two q11EdgeS000G003082F02LogY
  have hBridge10 : (q11EdgeS000G003082F02LogY ^ 2) = N3.frac (4637023430890420989721) (231996471871775248248601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4637023430890420989721 : Int) * (231996471871775248248601 : Int) = (4637023430890420989721 : Int) * 1 * 231996471871775248248601 := rfl
  have hBridge15 : (q11EdgeS000G003082F02LogP0 * (q11EdgeS000G003082F02LogY ^ 2)) = N3.frac (4637023430890420989721) (231996471871775248248601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4637023430890420989721 : Int) * 231996471871775248248601 = (4637023430890420989721 : Int) * 231996471871775248248601 := rfl
  have hBridge19 : (q11EdgeS000G003082F02LogP0 * (q11EdgeS000G003082F02LogY ^ 2)) = q11EdgeS000G003082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F02LogY ^ 2) 0 q11EdgeS000G003082F02LogP0 q11EdgeS000G003082F02LogP1 q11EdgeS000G003082F02LogP0_exact hBridge19
theorem q11EdgeS000G003082F02LogP2_exact : (q11EdgeS000G003082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G003082F02LogP2 := by
  have hBridge1 : q11EdgeS000G003082F02LogP2 = N3.frac (21501986298626770884592981864995725187657841) (53822362960951403957640808833051900917898457201) := rfl
  have hBridge2 : q11EdgeS000G003082F02LogP1 = N3.frac (4637023430890420989721) (231996471871775248248601) := rfl
  have hBridge3 : q11EdgeS000G003082F02LogY = N3.frac (-68095693189) (481660120699) := rfl
  have hInt4 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68095693189 : Int) * (-68095693189 : Int) * (231996471871775248248601 : Int) = (4637023430890420989721 : Int) * 481660120699 * 481660120699 := rfl
  have hBridge8 : (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) = N3.frac (4637023430890420989721) (231996471871775248248601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F02LogY ^ 2) = (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) := pow_two q11EdgeS000G003082F02LogY
  have hBridge10 : (q11EdgeS000G003082F02LogY ^ 2) = N3.frac (4637023430890420989721) (231996471871775248248601) := hBridge9.trans hBridge8
  have hInt11 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53822362960951403957640808833051900917898457201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4637023430890420989721 : Int) * (4637023430890420989721 : Int) * (53822362960951403957640808833051900917898457201 : Int) = (21501986298626770884592981864995725187657841 : Int) * 231996471871775248248601 * 231996471871775248248601 := rfl
  have hBridge15 : (q11EdgeS000G003082F02LogP1 * (q11EdgeS000G003082F02LogY ^ 2)) = N3.frac (21501986298626770884592981864995725187657841) (53822362960951403957640808833051900917898457201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53822362960951403957640808833051900917898457201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53822362960951403957640808833051900917898457201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21501986298626770884592981864995725187657841 : Int) * 53822362960951403957640808833051900917898457201 = (21501986298626770884592981864995725187657841 : Int) * 53822362960951403957640808833051900917898457201 := rfl
  have hBridge19 : (q11EdgeS000G003082F02LogP1 * (q11EdgeS000G003082F02LogY ^ 2)) = q11EdgeS000G003082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F02LogY ^ 2) 1 q11EdgeS000G003082F02LogP1 q11EdgeS000G003082F02LogP2 q11EdgeS000G003082F02LogP1_exact hBridge19
theorem q11EdgeS000G003082F02LogP3_exact : (q11EdgeS000G003082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G003082F02LogP3 := by
  have hBridge1 : q11EdgeS000G003082F02LogP3 = N3.frac (99705214277417133338090113715795864127490653567243053237126052361) (12486598314742840352277818890429646763421977043254428456309635206625801) := rfl
  have hBridge2 : q11EdgeS000G003082F02LogP2 = N3.frac (21501986298626770884592981864995725187657841) (53822362960951403957640808833051900917898457201) := rfl
  have hBridge3 : q11EdgeS000G003082F02LogY = N3.frac (-68095693189) (481660120699) := rfl
  have hInt4 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68095693189 : Int) * (-68095693189 : Int) * (231996471871775248248601 : Int) = (4637023430890420989721 : Int) * 481660120699 * 481660120699 := rfl
  have hBridge8 : (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) = N3.frac (4637023430890420989721) (231996471871775248248601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F02LogY ^ 2) = (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) := pow_two q11EdgeS000G003082F02LogY
  have hBridge10 : (q11EdgeS000G003082F02LogY ^ 2) = N3.frac (4637023430890420989721) (231996471871775248248601) := hBridge9.trans hBridge8
  have hInt11 : (53822362960951403957640808833051900917898457201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12486598314742840352277818890429646763421977043254428456309635206625801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21501986298626770884592981864995725187657841 : Int) * (4637023430890420989721 : Int) * (12486598314742840352277818890429646763421977043254428456309635206625801 : Int) = (99705214277417133338090113715795864127490653567243053237126052361 : Int) * 53822362960951403957640808833051900917898457201 * 231996471871775248248601 := rfl
  have hBridge15 : (q11EdgeS000G003082F02LogP2 * (q11EdgeS000G003082F02LogY ^ 2)) = N3.frac (99705214277417133338090113715795864127490653567243053237126052361) (12486598314742840352277818890429646763421977043254428456309635206625801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12486598314742840352277818890429646763421977043254428456309635206625801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12486598314742840352277818890429646763421977043254428456309635206625801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99705214277417133338090113715795864127490653567243053237126052361 : Int) * 12486598314742840352277818890429646763421977043254428456309635206625801 = (99705214277417133338090113715795864127490653567243053237126052361 : Int) * 12486598314742840352277818890429646763421977043254428456309635206625801 := rfl
  have hBridge19 : (q11EdgeS000G003082F02LogP2 * (q11EdgeS000G003082F02LogY ^ 2)) = q11EdgeS000G003082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F02LogY ^ 2) 2 q11EdgeS000G003082F02LogP2 q11EdgeS000G003082F02LogP3 q11EdgeS000G003082F02LogP2_exact hBridge19
theorem q11EdgeS000G003082F02LogP4_exact : (q11EdgeS000G003082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G003082F02LogP4 := by
  have hBridge1 : q11EdgeS000G003082F02LogP4 = N3.frac (462335414786333382749400112477974606618975057944917786238812549350127490674915288781281) (2896846754700393579860353326131601505410478745592333737552716060762225215261041531976028754401) := rfl
  have hBridge2 : q11EdgeS000G003082F02LogP3 = N3.frac (99705214277417133338090113715795864127490653567243053237126052361) (12486598314742840352277818890429646763421977043254428456309635206625801) := rfl
  have hBridge3 : q11EdgeS000G003082F02LogY = N3.frac (-68095693189) (481660120699) := rfl
  have hInt4 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68095693189 : Int) * (-68095693189 : Int) * (231996471871775248248601 : Int) = (4637023430890420989721 : Int) * 481660120699 * 481660120699 := rfl
  have hBridge8 : (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) = N3.frac (4637023430890420989721) (231996471871775248248601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F02LogY ^ 2) = (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) := pow_two q11EdgeS000G003082F02LogY
  have hBridge10 : (q11EdgeS000G003082F02LogY ^ 2) = N3.frac (4637023430890420989721) (231996471871775248248601) := hBridge9.trans hBridge8
  have hInt11 : (12486598314742840352277818890429646763421977043254428456309635206625801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2896846754700393579860353326131601505410478745592333737552716060762225215261041531976028754401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99705214277417133338090113715795864127490653567243053237126052361 : Int) * (4637023430890420989721 : Int) * (2896846754700393579860353326131601505410478745592333737552716060762225215261041531976028754401 : Int) = (462335414786333382749400112477974606618975057944917786238812549350127490674915288781281 : Int) * 12486598314742840352277818890429646763421977043254428456309635206625801 * 231996471871775248248601 := rfl
  have hBridge15 : (q11EdgeS000G003082F02LogP3 * (q11EdgeS000G003082F02LogY ^ 2)) = N3.frac (462335414786333382749400112477974606618975057944917786238812549350127490674915288781281) (2896846754700393579860353326131601505410478745592333737552716060762225215261041531976028754401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2896846754700393579860353326131601505410478745592333737552716060762225215261041531976028754401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2896846754700393579860353326131601505410478745592333737552716060762225215261041531976028754401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (462335414786333382749400112477974606618975057944917786238812549350127490674915288781281 : Int) * 2896846754700393579860353326131601505410478745592333737552716060762225215261041531976028754401 = (462335414786333382749400112477974606618975057944917786238812549350127490674915288781281 : Int) * 2896846754700393579860353326131601505410478745592333737552716060762225215261041531976028754401 := rfl
  have hBridge19 : (q11EdgeS000G003082F02LogP3 * (q11EdgeS000G003082F02LogY ^ 2)) = q11EdgeS000G003082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F02LogY ^ 2) 3 q11EdgeS000G003082F02LogP3 q11EdgeS000G003082F02LogP4 q11EdgeS000G003082F02LogP3_exact hBridge19
theorem q11EdgeS000G003082F02LogP5_exact : (q11EdgeS000G003082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G003082F02LogP5 := by
  have hBridge1 : q11EdgeS000G003082F02LogP5 = N3.frac (2143860151294669497217242168417386366108887297315364832847032386239312232002824382948304412118292755918212601) (672058226643693271555748423321283501436383955643963947850506380148643536481691700690470144631370302184835590820843001) := rfl
  have hBridge2 : q11EdgeS000G003082F02LogP4 = N3.frac (462335414786333382749400112477974606618975057944917786238812549350127490674915288781281) (2896846754700393579860353326131601505410478745592333737552716060762225215261041531976028754401) := rfl
  have hBridge3 : q11EdgeS000G003082F02LogY = N3.frac (-68095693189) (481660120699) := rfl
  have hInt4 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68095693189 : Int) * (-68095693189 : Int) * (231996471871775248248601 : Int) = (4637023430890420989721 : Int) * 481660120699 * 481660120699 := rfl
  have hBridge8 : (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) = N3.frac (4637023430890420989721) (231996471871775248248601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F02LogY ^ 2) = (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) := pow_two q11EdgeS000G003082F02LogY
  have hBridge10 : (q11EdgeS000G003082F02LogY ^ 2) = N3.frac (4637023430890420989721) (231996471871775248248601) := hBridge9.trans hBridge8
  have hInt11 : (2896846754700393579860353326131601505410478745592333737552716060762225215261041531976028754401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (672058226643693271555748423321283501436383955643963947850506380148643536481691700690470144631370302184835590820843001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (462335414786333382749400112477974606618975057944917786238812549350127490674915288781281 : Int) * (4637023430890420989721 : Int) * (672058226643693271555748423321283501436383955643963947850506380148643536481691700690470144631370302184835590820843001 : Int) = (2143860151294669497217242168417386366108887297315364832847032386239312232002824382948304412118292755918212601 : Int) * 2896846754700393579860353326131601505410478745592333737552716060762225215261041531976028754401 * 231996471871775248248601 := rfl
  have hBridge15 : (q11EdgeS000G003082F02LogP4 * (q11EdgeS000G003082F02LogY ^ 2)) = N3.frac (2143860151294669497217242168417386366108887297315364832847032386239312232002824382948304412118292755918212601) (672058226643693271555748423321283501436383955643963947850506380148643536481691700690470144631370302184835590820843001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (672058226643693271555748423321283501436383955643963947850506380148643536481691700690470144631370302184835590820843001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (672058226643693271555748423321283501436383955643963947850506380148643536481691700690470144631370302184835590820843001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2143860151294669497217242168417386366108887297315364832847032386239312232002824382948304412118292755918212601 : Int) * 672058226643693271555748423321283501436383955643963947850506380148643536481691700690470144631370302184835590820843001 = (2143860151294669497217242168417386366108887297315364832847032386239312232002824382948304412118292755918212601 : Int) * 672058226643693271555748423321283501436383955643963947850506380148643536481691700690470144631370302184835590820843001 := rfl
  have hBridge19 : (q11EdgeS000G003082F02LogP4 * (q11EdgeS000G003082F02LogY ^ 2)) = q11EdgeS000G003082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F02LogY ^ 2) 4 q11EdgeS000G003082F02LogP4 q11EdgeS000G003082F02LogP5 q11EdgeS000G003082F02LogP4_exact hBridge19
theorem q11EdgeS000G003082F02LogP6_exact : (q11EdgeS000G003082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G003082F02LogP6 := by
  have hBridge1 : q11EdgeS000G003082F02LogP6 = N3.frac (9941129754105665370441884148159192825957813665215449907839314721684352714435641228684876494897079771409184296411760974311713674321) (155915137473738740777198570622644590092316030639526547247869673854949103779961963161434098527198926057045728978158846997568714479491638891601) := rfl
  have hBridge2 : q11EdgeS000G003082F02LogP5 = N3.frac (2143860151294669497217242168417386366108887297315364832847032386239312232002824382948304412118292755918212601) (672058226643693271555748423321283501436383955643963947850506380148643536481691700690470144631370302184835590820843001) := rfl
  have hBridge3 : q11EdgeS000G003082F02LogY = N3.frac (-68095693189) (481660120699) := rfl
  have hInt4 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68095693189 : Int) * (-68095693189 : Int) * (231996471871775248248601 : Int) = (4637023430890420989721 : Int) * 481660120699 * 481660120699 := rfl
  have hBridge8 : (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) = N3.frac (4637023430890420989721) (231996471871775248248601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F02LogY ^ 2) = (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) := pow_two q11EdgeS000G003082F02LogY
  have hBridge10 : (q11EdgeS000G003082F02LogY ^ 2) = N3.frac (4637023430890420989721) (231996471871775248248601) := hBridge9.trans hBridge8
  have hInt11 : (672058226643693271555748423321283501436383955643963947850506380148643536481691700690470144631370302184835590820843001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (155915137473738740777198570622644590092316030639526547247869673854949103779961963161434098527198926057045728978158846997568714479491638891601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2143860151294669497217242168417386366108887297315364832847032386239312232002824382948304412118292755918212601 : Int) * (4637023430890420989721 : Int) * (155915137473738740777198570622644590092316030639526547247869673854949103779961963161434098527198926057045728978158846997568714479491638891601 : Int) = (9941129754105665370441884148159192825957813665215449907839314721684352714435641228684876494897079771409184296411760974311713674321 : Int) * 672058226643693271555748423321283501436383955643963947850506380148643536481691700690470144631370302184835590820843001 * 231996471871775248248601 := rfl
  have hBridge15 : (q11EdgeS000G003082F02LogP5 * (q11EdgeS000G003082F02LogY ^ 2)) = N3.frac (9941129754105665370441884148159192825957813665215449907839314721684352714435641228684876494897079771409184296411760974311713674321) (155915137473738740777198570622644590092316030639526547247869673854949103779961963161434098527198926057045728978158846997568714479491638891601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (155915137473738740777198570622644590092316030639526547247869673854949103779961963161434098527198926057045728978158846997568714479491638891601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (155915137473738740777198570622644590092316030639526547247869673854949103779961963161434098527198926057045728978158846997568714479491638891601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9941129754105665370441884148159192825957813665215449907839314721684352714435641228684876494897079771409184296411760974311713674321 : Int) * 155915137473738740777198570622644590092316030639526547247869673854949103779961963161434098527198926057045728978158846997568714479491638891601 = (9941129754105665370441884148159192825957813665215449907839314721684352714435641228684876494897079771409184296411760974311713674321 : Int) * 155915137473738740777198570622644590092316030639526547247869673854949103779961963161434098527198926057045728978158846997568714479491638891601 := rfl
  have hBridge19 : (q11EdgeS000G003082F02LogP5 * (q11EdgeS000G003082F02LogY ^ 2)) = q11EdgeS000G003082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F02LogY ^ 2) 5 q11EdgeS000G003082F02LogP5 q11EdgeS000G003082F02LogP6 q11EdgeS000G003082F02LogP5_exact hBridge19
def q11EdgeS000G003082F02LogPositive : QI := ⟨((3497628962761 : Rat) / 1099511627776), ((874407240701 : Rat) / 274877906944)⟩
theorem q11EdgeS000G003082F02LogPositive_exact : logPos q11EdgeS000G003082F02LogArgument q11EdgeS000G003082F02LogK = q11EdgeS000G003082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G003082F02LogArgument q11EdgeS000G003082F02LogK q11EdgeS000G003082F02LogDown q11EdgeS000G003082F02LogUp q11EdgeS000G003082F02LogY q11EdgeS000G003082F02LogH0 q11EdgeS000G003082F02LogP6 q11EdgeS000G003082F02LogPositive
    q11EdgeS000G003082F02LogDown_exact q11EdgeS000G003082F02LogUp_exact q11EdgeS000G003082F02LogY_exact q11EdgeS000G003082F02LogH0_exact q11EdgeS000G003082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F02LogDown = N3.frac (206782213755) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G003082F02LogUp = N3.frac (827128855021) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G003082F02LogY = N3.frac (-68095693189) (481660120699) := rfl
  have hBridge7 : q11EdgeS000G003082F02LogH0 = N3.frac (2344385336853821581359847125738797638154062804653331519858426076897637338613102946474764239053589141569635517343614383628) (2328681755320397185940668286808247332477070406306335079302004607215049853909061742892479051147698097070455322194220998465) := rfl
  have hBridge8 : q11EdgeS000G003082F02LogP6 = N3.frac (9941129754105665370441884148159192825957813665215449907839314721684352714435641228684876494897079771409184296411760974311713674321) (155915137473738740777198570622644590092316030639526547247869673854949103779961963161434098527198926057045728978158846997568714479491638891601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (206782213755 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206782213754 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G003082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (481660120699 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481660120698 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-68095693189 : Int) * 1 < (0 : Int) * 481660120699 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68095693188 rfl
  have hBridge16 : q11EdgeS000G003082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G003082F02LogY) = N3.frac (68095693189) (481660120699) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-68095693189) (481660120699))
  have hInt18 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2328681755320397185940668286808247332477070406306335079302004607215049853909061742892479051147698097070455322194220998465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1121633135337181693996802232876781959629550514551430325064941275783854998883140996051434765155129259910968128794955419640932193727035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-68095693189 : Int) * (2344385336853821581359847125738797638154062804653331519858426076897637338613102946474764239053589141569635517343614383628 : Int) * (1121633135337181693996802232876781959629550514551430325064941275783854998883140996051434765155129259910968128794955419640932193727035 : Int) = (-159642544615188248946426951278252668921496901059510104682982442848858433169188361018417434753702257913587786067588053355859632709692 : Int) * 481660120699 * 2328681755320397185940668286808247332477070406306335079302004607215049853909061742892479051147698097070455322194220998465 := rfl
  have hBridge22 : (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogH0) = N3.frac (-159642544615188248946426951278252668921496901059510104682982442848858433169188361018417434753702257913587786067588053355859632709692) (1121633135337181693996802232876781959629550514551430325064941275783854998883140996051434765155129259910968128794955419640932193727035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1121633135337181693996802232876781959629550514551430325064941275783854998883140996051434765155129259910968128794955419640932193727035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1121633135337181693996802232876781959629550514551430325064941275783854998883140996051434765155129259910968128794955419640932193727035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-159642544615188248946426951278252668921496901059510104682982442848858433169188361018417434753702257913587786067588053355859632709692 : Int) * (1121633135337181693996802232876781959629550514551430325064941275783854998883140996051434765155129259910968128794955419640932193727035 : Int) = (-319285089230376497892853902556505337842993802119020209365964885697716866338376722036834869507404515827175572135176106711719265419384 : Int) * 1 * 1121633135337181693996802232876781959629550514551430325064941275783854998883140996051434765155129259910968128794955419640932193727035 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogH0)) = N3.frac (-319285089230376497892853902556505337842993802119020209365964885697716866338376722036834869507404515827175572135176106711719265419384) (1121633135337181693996802232876781959629550514551430325064941275783854998883140996051434765155129259910968128794955419640932193727035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (155915137473738740777198570622644590092316030639526547247869673854949103779961963161434098527198926057045728978158846997568714479491638891601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75098103934402179825537736593193268846444318870286938907623633379596549945158356313965339518544892859019821978982432179643620775738211748689860237349099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68095693189 : Int) * (9941129754105665370441884148159192825957813665215449907839314721684352714435641228684876494897079771409184296411760974311713674321 : Int) * (75098103934402179825537736593193268846444318870286938907623633379596549945158356313965339518544892859019821978982432179643620775738211748689860237349099 : Int) = (676948121687618402152312572308131013806313154403742838506824301199828607744268756395004335760869268245938068025212108917934164815378683899669 : Int) * 481660120699 * 155915137473738740777198570622644590092316030639526547247869673854949103779961963161434098527198926057045728978158846997568714479491638891601 := rfl
  have hBridge32 : ((-q11EdgeS000G003082F02LogY) * q11EdgeS000G003082F02LogP6) = N3.frac (676948121687618402152312572308131013806313154403742838506824301199828607744268756395004335760869268245938068025212108917934164815378683899669) (75098103934402179825537736593193268846444318870286938907623633379596549945158356313965339518544892859019821978982432179643620775738211748689860237349099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (481660120699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-68095693189 : Int) * (-68095693189 : Int) * (231996471871775248248601 : Int) = (4637023430890420989721 : Int) * 481660120699 * 481660120699 := rfl
  have hBridge37 : (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) = N3.frac (4637023430890420989721) (231996471871775248248601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G003082F02LogY ^ 2) = (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogY) := pow_two q11EdgeS000G003082F02LogY
  have hBridge39 : (q11EdgeS000G003082F02LogY ^ 2) = N3.frac (4637023430890420989721) (231996471871775248248601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 231996471871775248248601 - (4637023430890420989721 : Int) * 1) * (231996471871775248248601 : Int) = (227359448440884827258880 : Int) * 1 * 231996471871775248248601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G003082F02LogY ^ 2)) = N3.frac (227359448440884827258880) (231996471871775248248601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (75098103934402179825537736593193268846444318870286938907623633379596549945158356313965339518544892859019821978982432179643620775738211748689860237349099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (231996471871775248248601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (73597082540629712826489810485849721874377713740740502950040978727422141572885353944885304815380047185283251610464372602077855588672609426666331171717120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (227359448440884827258880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (676948121687618402152312572308131013806313154403742838506824301199828607744268756395004335760869268245938068025212108917934164815378683899669 : Int) * 231996471871775248248601 * (73597082540629712826489810485849721874377713740740502950040978727422141572885353944885304815380047185283251610464372602077855588672609426666331171717120 : Int) = (676948121687618402152312572308131013806313154403742838506824301199828607744268756395004335760869268245938068025212108917934164815378683899669 : Int) * 75098103934402179825537736593193268846444318870286938907623633379596549945158356313965339518544892859019821978982432179643620775738211748689860237349099 * (227359448440884827258880 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G003082F02LogY) * q11EdgeS000G003082F02LogP6) / ((1 : Rat) - (q11EdgeS000G003082F02LogY ^ 2))) = N3.frac (676948121687618402152312572308131013806313154403742838506824301199828607744268756395004335760869268245938068025212108917934164815378683899669) (73597082540629712826489810485849721874377713740740502950040978727422141572885353944885304815380047185283251610464372602077855588672609426666331171717120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (73597082540629712826489810485849721874377713740740502950040978727422141572885353944885304815380047185283251610464372602077855588672609426666331171717120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (36798541270314856413244905242924860937188856870370251475020489363711070786442676972442652407690023592641625805232186301038927794336304713333165585858560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (676948121687618402152312572308131013806313154403742838506824301199828607744268756395004335760869268245938068025212108917934164815378683899669 : Int) * (36798541270314856413244905242924860937188856870370251475020489363711070786442676972442652407690023592641625805232186301038927794336304713333165585858560 : Int) = (676948121687618402152312572308131013806313154403742838506824301199828607744268756395004335760869268245938068025212108917934164815378683899669 : Int) * 1 * 73597082540629712826489810485849721874377713740740502950040978727422141572885353944885304815380047185283251610464372602077855588672609426666331171717120 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G003082F02LogY) * q11EdgeS000G003082F02LogP6) / ((1 : Rat) - (q11EdgeS000G003082F02LogY ^ 2)))) = N3.frac (676948121687618402152312572308131013806313154403742838506824301199828607744268756395004335760869268245938068025212108917934164815378683899669) (36798541270314856413244905242924860937188856870370251475020489363711070786442676972442652407690023592641625805232186301038927794336304713333165585858560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G003082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G003082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G003082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G003082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((827128855021 : Int) * 274877906944 - (206782213755 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G003082F02LogUp - q11EdgeS000G003082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (827128855020 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (206782213755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (827128855020 : Int) = (1 : Int) * 1099511627776 * (206782213755 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G003082F02LogUp - q11EdgeS000G003082F02LogDown) / q11EdgeS000G003082F02LogDown) = N3.frac (1) (827128855020) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1121633135337181693996802232876781959629550514551430325064941275783854998883140996051434765155129259910968128794955419640932193727035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (36798541270314856413244905242924860937188856870370251475020489363711070786442676972442652407690023592641625805232186301038927794336304713333165585858560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8500463033442731831459573111115642876490625937055528090729733043017257351668258380634252706176395449900215561008635035539992320491686388779961250333327360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-319285089230376497892853902556505337842993802119020209365964885697716866338376722036834869507404515827175572135176106711719265419384 : Int) * 36798541270314856413244905242924860937188856870370251475020489363711070786442676972442652407690023592641625805232186301038927794336304713333165585858560 - (676948121687618402152312572308131013806313154403742838506824301199828607744268756395004335760869268245938068025212108917934164815378683899669 : Int) * 1121633135337181693996802232876781959629550514551430325064941275783854998883140996051434765155129259910968128794955419640932193727035) * (8500463033442731831459573111115642876490625937055528090729733043017257351668258380634252706176395449900215561008635035539992320491686388779961250333327360 : Int) = (-2419749392916944909601941709170833122884455377873079757747294605961915137262386317000476033129629918307738390208070563098755258933406540490821833258761203 : Int) * 1121633135337181693996802232876781959629550514551430325064941275783854998883140996051434765155129259910968128794955419640932193727035 * 36798541270314856413244905242924860937188856870370251475020489363711070786442676972442652407690023592641625805232186301038927794336304713333165585858560 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082F02LogY) * q11EdgeS000G003082F02LogP6) / ((1 : Rat) - (q11EdgeS000G003082F02LogY ^ 2))))) = N3.frac (-2419749392916944909601941709170833122884455377873079757747294605961915137262386317000476033129629918307738390208070563098755258933406540490821833258761203) (8500463033442731831459573111115642876490625937055528090729733043017257351668258380634252706176395449900215561008635035539992320491686388779961250333327360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G003082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8500463033442731831459573111115642876490625937055528090729733043017257351668258380634252706176395449900215561008635035539992320491686388779961250333327360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (162133465451101910237494909498513085870564001790152131857485447750420710595479171383557371257331761358265219898388577185439917001565673614119744307200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2419749392916944909601941709170833122884455377873079757747294605961915137262386317000476033129629918307738390208070563098755258933406540490821833258761203 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 8500463033442731831459573111115642876490625937055528090729733043017257351668258380634252706176395449900215561008635035539992320491686388779961250333327360) * (162133465451101910237494909498513085870564001790152131857485447750420710595479171383557371257331761358265219898388577185439917001565673614119744307200000000000000000000 : Int) = (515758715295932834816065877748093953092580467383927946412582676162895509270167490739679774107872113921177802719093927573964384838872443895775850207099002690125463770137 : Int) * 8500463033442731831459573111115642876490625937055528090729733043017257351668258380634252706176395449900215561008635035539992320491686388779961250333327360 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082F02LogY) * q11EdgeS000G003082F02LogP6) / ((1 : Rat) - (q11EdgeS000G003082F02LogY ^ 2))))) + ((q11EdgeS000G003082F02LogK : Rat) * L2.lo)) = N3.frac (515758715295932834816065877748093953092580467383927946412582676162895509270167490739679774107872113921177802719093927573964384838872443895775850207099002690125463770137) (162133465451101910237494909498513085870564001790152131857485447750420710595479171383557371257331761358265219898388577185439917001565673614119744307200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1121633135337181693996802232876781959629550514551430325064941275783854998883140996051434765155129259910968128794955419640932193727035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (36798541270314856413244905242924860937188856870370251475020489363711070786442676972442652407690023592641625805232186301038927794336304713333165585858560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1700092606688546366291914622223128575298125187411105618145946608603451470333651676126850541235279089980043112201727007107998464098337277755992250066665472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-319285089230376497892853902556505337842993802119020209365964885697716866338376722036834869507404515827175572135176106711719265419384 : Int) * 36798541270314856413244905242924860937188856870370251475020489363711070786442676972442652407690023592641625805232186301038927794336304713333165585858560 + (676948121687618402152312572308131013806313154403742838506824301199828607744268756395004335760869268245938068025212108917934164815378683899669 : Int) * 1121633135337181693996802232876781959629550514551430325064941275783854998883140996051434765155129259910968128794955419640932193727035) * (1700092606688546366291914622223128575298125187411105618145946608603451470333651676126850541235279089980043112201727007107998464098337277755992250066665472 : Int) = (-483949878520838975476452401475292942895619769898912616082553082914352462021613100044524773535027583037243357655689435134221452922664191269223376259422825 : Int) * 1121633135337181693996802232876781959629550514551430325064941275783854998883140996051434765155129259910968128794955419640932193727035 * 36798541270314856413244905242924860937188856870370251475020489363711070786442676972442652407690023592641625805232186301038927794336304713333165585858560 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082F02LogY) * q11EdgeS000G003082F02LogP6) / ((1 : Rat) - (q11EdgeS000G003082F02LogY ^ 2))))) = N3.frac (-483949878520838975476452401475292942895619769898912616082553082914352462021613100044524773535027583037243357655689435134221452922664191269223376259422825) (1700092606688546366291914622223128575298125187411105618145946608603451470333651676126850541235279089980043112201727007107998464098337277755992250066665472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1700092606688546366291914622223128575298125187411105618145946608603451470333651676126850541235279089980043112201727007107998464098337277755992250066665472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (827128855020 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8500463033442731831459573111115642876490625937055528090729733043017257351668258380634252706176395449900215561008635035539992320491686388779961250333327360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-483949878520838975476452401475292942895619769898912616082553082914352462021613100044524773535027583037243357655689435134221452922664191269223376259422825 : Int) * 827128855020 + (1 : Int) * 1700092606688546366291914622223128575298125187411105618145946608603451470333651676126850541235279089980043112201727007107998464098337277755992250066665472) * (8500463033442731831459573111115642876490625937055528090729733043017257351668258380634252706176395449900215561008635035539992320491686388779961250333327360 : Int) = (-2419749392593917805095577981118275604891356333197322095377718235145252290149340862387937559187035989959083517797443886103378945856764668698093091054879757 : Int) * 1700092606688546366291914622223128575298125187411105618145946608603451470333651676126850541235279089980043112201727007107998464098337277755992250066665472 * 827128855020 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082F02LogY) * q11EdgeS000G003082F02LogP6) / ((1 : Rat) - (q11EdgeS000G003082F02LogY ^ 2))))) + ((q11EdgeS000G003082F02LogUp - q11EdgeS000G003082F02LogDown) / q11EdgeS000G003082F02LogDown)) = N3.frac (-2419749392593917805095577981118275604891356333197322095377718235145252290149340862387937559187035989959083517797443886103378945856764668698093091054879757) (8500463033442731831459573111115642876490625937055528090729733043017257351668258380634252706176395449900215561008635035539992320491686388779961250333327360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G003082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8500463033442731831459573111115642876490625937055528090729733043017257351668258380634252706176395449900215561008635035539992320491686388779961250333327360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (162133465451101910237494909498513085870564001790152131857485447750420710595479171383557371257331761358265219898388577185439917001565673614119744307200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2419749392593917805095577981118275604891356333197322095377718235145252290149340862387937559187035989959083517797443886103378945856764668698093091054879757 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 8500463033442731831459573111115642876490625937055528090729733043017257351668258380634252706176395449900215561008635035539992320491686388779961250333327360) * (162133465451101910237494909498513085870564001790152131857485447750420710595479171383557371257331761358265219898388577185439917001565673614119744307200000000000000000000 : Int) = (515758715302094087878292479219418323994649500248142574188767320871565943984803227583315805462794126636552294142538840565390421499671185178628570540319291499785417960423 : Int) * 8500463033442731831459573111115642876490625937055528090729733043017257351668258380634252706176395449900215561008635035539992320491686388779961250333327360 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082F02LogY) * q11EdgeS000G003082F02LogP6) / ((1 : Rat) - (q11EdgeS000G003082F02LogY ^ 2))))) + ((q11EdgeS000G003082F02LogUp - q11EdgeS000G003082F02LogDown) / q11EdgeS000G003082F02LogDown)) + ((q11EdgeS000G003082F02LogK : Rat) * L2.hi)) = N3.frac (515758715302094087878292479219418323994649500248142574188767320871565943984803227583315805462794126636552294142538840565390421499671185178628570540319291499785417960423) (162133465451101910237494909498513085870564001790152131857485447750420710595479171383557371257331761358265219898388577185439917001565673614119744307200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (162133465451101910237494909498513085870564001790152131857485447750420710595479171383557371257331761358265219898388577185439917001565673614119744307200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497628962761 : Int) * 162133465451101910237494909498513085870564001790152131857485447750420710595479171383557371257331761358265219898388577185439917001565673614119744307200000000000000000000 ≤ (515758715295932834816065877748093953092580467383927946412582676162895509270167490739679774107872113921177802719093927573964384838872443895775850207099002690125463770137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105657492503671318955108440959644638210344567705947067087864329603978637291192981213363297141954439247546146245825757967060052299832506395300614426851591570246768525312 rfl
  have hInt115 : (515758715295932834816065877748093953092580467383927946412582676162895509270167490739679774107872113921177802719093927573964384838872443895775850207099002690125463770137 : Int) * 1099511627776 < ((3497628962761 : Int)+1) * 162133465451101910237494909498513085870564001790152131857485447750420710595479171383557371257331761358265219898388577185439917001565673614119744307200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56475972947430591282386468538868447660219434084205064769621118146442073304286190170194074115377322110719073652562819218379864701733167218819129880348408429753231474687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082F02LogY) * q11EdgeS000G003082F02LogP6) / ((1 : Rat) - (q11EdgeS000G003082F02LogY ^ 2))))) + ((q11EdgeS000G003082F02LogK : Rat) * L2.lo))) = N3.frac (3497628962761) 1099511627776 := root129_rdn_cert (3497628962761 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (162133465451101910237494909498513085870564001790152131857485447750420710595479171383557371257331761358265219898388577185439917001565673614119744307200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497628962804 : Int)-1) * 162133465451101910237494909498513085870564001790152131857485447750420710595479171383557371257331761358265219898388577185439917001565673614119744307200000000000000000000 < (515758715302094087878292479219418323994649500248142574188767320871565943984803227583315805462794126636552294142538840565390421499671185178628570540319291499785417960423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70421327146026291684617879055186842501321458542279239439930497900985860128497004638830694549597308620474483183036616601659134475359185051004230622505256373198675509247 rfl
  have hInt119 : (515758715302094087878292479219418323994649500248142574188767320871565943984803227583315805462794126636552294142538840565390421499671185178628570540319291499785417960423 : Int) * 1099511627776 ≤ (3497628962804 : Int) * 162133465451101910237494909498513085870564001790152131857485447750420710595479171383557371257331761358265219898388577185439917001565673614119744307200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91712138305075618552877030443326243369242543247872892417554949849434850466982166744726676707734452737790736715351960583780782526206488563115513684694743626801324490752 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082F02LogY) * q11EdgeS000G003082F02LogP6) / ((1 : Rat) - (q11EdgeS000G003082F02LogY ^ 2))))) + ((q11EdgeS000G003082F02LogUp - q11EdgeS000G003082F02LogDown) / q11EdgeS000G003082F02LogDown)) + ((q11EdgeS000G003082F02LogK : Rat) * L2.hi))) = N3.frac (3497628962804) 1099511627776 := root129_rup_cert (3497628962804 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G003082F02LogPositive.lo = N3.frac (3497628962761) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G003082F02LogPositive.hi = N3.frac (874407240701) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497628962761 : Int) * 1099511627776 = (3497628962761 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082F02LogY) * q11EdgeS000G003082F02LogP6) / ((1 : Rat) - (q11EdgeS000G003082F02LogY ^ 2))))) + ((q11EdgeS000G003082F02LogK : Rat) * L2.lo))) = q11EdgeS000G003082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497628962804 : Int) * 274877906944 = (874407240701 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G003082F02LogY * q11EdgeS000G003082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082F02LogY) * q11EdgeS000G003082F02LogP6) / ((1 : Rat) - (q11EdgeS000G003082F02LogY ^ 2))))) + ((q11EdgeS000G003082F02LogUp - q11EdgeS000G003082F02LogDown) / q11EdgeS000G003082F02LogDown)) + ((q11EdgeS000G003082F02LogK : Rat) * L2.hi))) = q11EdgeS000G003082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G003082F02LogValue : QI := ⟨((3497628962761 : Rat) / 1099511627776), ((874407240701 : Rat) / 274877906944)⟩
theorem q11EdgeS000G003082F02LogValue_exact : logI q11EdgeS000G003082F02LogArgument = q11EdgeS000G003082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G003082F02LogArgument q11EdgeS000G003082F02LogK q11EdgeS000G003082F02LogPositive q11EdgeS000G003082F02LogValue q11EdgeS000G003082F02LogK_exact q11EdgeS000G003082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F02LogArgument = N3.frac (601824122931328457203100031814054844676176441) (25000360321062689776075068417449436025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25000360321062689776075068417449436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25000360321062689776075068417449436024999999 rfl
  have hInt7 : (0 : Int) * 25000360321062689776075068417449436025000000 < (601824122931328457203100031814054844676176441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 601824122931328457203100031814054844676176440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G003082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082F02LogPositive.lo = N3.frac (3497628962761) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G003082F02LogPositive.hi = N3.frac (874407240701) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G003082F02LogValue.lo = N3.frac (3497628962761) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G003082F02LogValue.hi = N3.frac (874407240701) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3497628962761 : Int) * 1099511627776 = (3497628962761 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G003082F02LogPositive.lo = q11EdgeS000G003082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (874407240701 : Int) * 274877906944 = (874407240701 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G003082F02LogPositive.hi = q11EdgeS000G003082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G003082F02AtanMagnitude : Rat := ((24532084667938235528021 : Rat) / 30737215850000000000)
def q11EdgeS000G003082F02AtanReduced : Rat := ((30737215850000000000 : Rat) / 24532084667938235528021)
def q11EdgeS000G003082F02AtanRatio : Rat := ((30737215850000000000 : Rat) / 24532084667938235528021)
def q11EdgeS000G003082F02AtanDown : Rat := ((1377621457 : Rat) / 1099511627776)
def q11EdgeS000G003082F02AtanUp : Rat := ((688810729 : Rat) / 549755813888)
def q11EdgeS000G003082F02AtanIndex : Nat := 0
theorem q11EdgeS000G003082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G003082F02AtanArgument = q11EdgeS000G003082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G003082F02AtanArgument = N3.frac (24532084667938235528021) (30737215850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt5 : (0 : Int) * 30737215850000000000 ≤ (24532084667938235528021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24532084667938235528021 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G003082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G003082F02AtanMagnitude = N3.frac (24532084667938235528021) (30737215850000000000) := rfl
  have hInt8 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24532084667938235528021 : Int) * 30737215850000000000 = (24532084667938235528021 : Int) * 30737215850000000000 := rfl
  have hBridge11 : q11EdgeS000G003082F02AtanArgument = q11EdgeS000G003082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G003082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G003082F02AtanMagnitude = q11EdgeS000G003082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G003082F02AtanMagnitude = N3.frac (24532084667938235528021) (30737215850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt5 : (1 : Int) * 30737215850000000000 < (24532084667938235528021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24501347452088235528020 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G003082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24532084667938235528021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24532084667938235528021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 30737215850000000000 * (24532084667938235528021 : Int) = (30737215850000000000 : Int) * 1 * (24532084667938235528021 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G003082F02AtanMagnitude) = N3.frac (30737215850000000000) (24532084667938235528021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G003082F02AtanReduced = N3.frac (30737215850000000000) (24532084667938235528021) := rfl
  have hInt14 : (24532084667938235528021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24532084667938235528021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30737215850000000000 : Int) * 24532084667938235528021 = (30737215850000000000 : Int) * 24532084667938235528021 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G003082F02AtanMagnitude) = q11EdgeS000G003082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G003082F02AtanIndex_exact : atIdx q11EdgeS000G003082F02AtanReduced = q11EdgeS000G003082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G003082F02AtanReduced = N3.frac (30737215850000000000) (24532084667938235528021) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24532084667938235528021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24532084667938235528020 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (30737215850000000000 : Int) * 8 < (1 : Int) * 24532084667938235528021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24286186941138235528020 rfl
  have hBridge13 : q11EdgeS000G003082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G003082F02AtanIndex]
theorem q11EdgeS000G003082F02AtanRatio_exact : (q11EdgeS000G003082F02AtanReduced - (q11EdgeS000G003082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G003082F02AtanReduced * ((q11EdgeS000G003082F02AtanIndex : Rat) / 4)) = q11EdgeS000G003082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G003082F02AtanReduced = N3.frac (30737215850000000000) (24532084667938235528021) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G003082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G003082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G003082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G003082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24532084667938235528021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24532084667938235528021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((30737215850000000000 : Int) * 1 - (0 : Int) * 24532084667938235528021) * (24532084667938235528021 : Int) = (30737215850000000000 : Int) * 24532084667938235528021 * 1 := rfl
  have hBridge16 : (q11EdgeS000G003082F02AtanReduced - ((q11EdgeS000G003082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (30737215850000000000) (24532084667938235528021) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24532084667938235528021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30737215850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24532084667938235528021 * 1 := rfl
  have hBridge22 : (q11EdgeS000G003082F02AtanReduced * ((q11EdgeS000G003082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G003082F02AtanReduced * ((q11EdgeS000G003082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24532084667938235528021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24532084667938235528021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (30737215850000000000 : Int) * 1 * (24532084667938235528021 : Int) = (30737215850000000000 : Int) * 24532084667938235528021 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082F02AtanReduced - ((q11EdgeS000G003082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082F02AtanReduced * ((q11EdgeS000G003082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (30737215850000000000) (24532084667938235528021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G003082F02AtanRatio = N3.frac (30737215850000000000) (24532084667938235528021) := rfl
  have hInt35 : (24532084667938235528021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24532084667938235528021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (30737215850000000000 : Int) * 24532084667938235528021 = (30737215850000000000 : Int) * 24532084667938235528021 := rfl
  have hBridge38 : ((q11EdgeS000G003082F02AtanReduced - ((q11EdgeS000G003082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082F02AtanReduced * ((q11EdgeS000G003082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G003082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G003082F02AtanDown_exact : rdn q11EdgeS000G003082F02AtanRatio = q11EdgeS000G003082F02AtanDown := by
  have hBridge1 : q11EdgeS000G003082F02AtanRatio = N3.frac (30737215850000000000) (24532084667938235528021) := rfl
  have hInt2 : 0 < (24532084667938235528021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (1377621457 : Int) * 24532084667938235528021 ≤ (30737215850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9043334235478545653403 rfl
  have hInt4 : (30737215850000000000 : Int) * 1099511627776 < ((1377621457 : Int)+1) * 24532084667938235528021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15488750432459689874617 rfl
  have hBridge5 : (rdn q11EdgeS000G003082F02AtanRatio) = N3.frac (1377621457) 1099511627776 := root129_rdn_cert (1377621457 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082F02AtanDown = N3.frac (1377621457) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1377621457 : Int) * 1099511627776 = (1377621457 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G003082F02AtanRatio) = q11EdgeS000G003082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G003082F02AtanUp_exact : rup q11EdgeS000G003082F02AtanRatio = q11EdgeS000G003082F02AtanUp := by
  have hBridge1 : q11EdgeS000G003082F02AtanRatio = N3.frac (30737215850000000000) (24532084667938235528021) := rfl
  have hInt2 : 0 < (24532084667938235528021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((1377621458 : Int)-1) * 24532084667938235528021 < (30737215850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9043334235478545653402 rfl
  have hInt4 : (30737215850000000000 : Int) * 1099511627776 ≤ (1377621458 : Int) * 24532084667938235528021 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15488750432459689874618 rfl
  have hBridge5 : (rup q11EdgeS000G003082F02AtanRatio) = N3.frac (1377621458) 1099511627776 := root129_rup_cert (1377621458 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082F02AtanUp = N3.frac (688810729) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1377621458 : Int) * 549755813888 = (688810729 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G003082F02AtanRatio) = q11EdgeS000G003082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G003082F02AtanH0 : Rat := ((8947491145478690496827527682786833488902228454065371747319133329608171044436066621206894895714435527126095714808622082949733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G003082F02AtanH1 : Rat := ((2467062702727408672183020809078990857371791111298616049062769727002445400526201836375683513994464443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G003082F02AtanH2 : Rat := ((1224423642912808635706280929137774305213408613827592248210253716898075826213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G003082F02AtanH3 : Rat := ((144688485431125631119992544392395479194987444765439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G003082F02AtanH4 : Rat := ((13298166935193011840542295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G003082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082F02AtanP1 : Rat := ((1897840878786802849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G003082F02AtanP2 : Rat := ((3601800001194264104137181567194516801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G003082F02AtanP3 : Rat := ((6835643279480829738427442497523424906294522034205166049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G003082F02AtanP4 : Rat := ((12972963248603000901988867887873006086564169584496366336175851119871273601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G003082F02AtanP5 : Rat := ((24620619972197615949238481358181322444287381346684508325658507715184632564014620260525289249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G003082F02AtanP6 : Rat := ((46726019044311432980880947912066149983917923857065505088086880065148110668792647582456781788160540439662270401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G003082F02AtanH6_exact : hsum (-q11EdgeS000G003082F02AtanDown ^ 2) 6 0 = q11EdgeS000G003082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G003082F02AtanDown = N3.frac (1377621457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1377621457 : Int) * (1377621457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1897840878786802849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanDown) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F02AtanDown ^ 2) = (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanDown) := pow_two q11EdgeS000G003082F02AtanDown
  have hBridge8 : (q11EdgeS000G003082F02AtanDown ^ 2) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F02AtanDown ^ 2)) = N3.frac (-1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G003082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G003082F02AtanH5_exact : hsum (-q11EdgeS000G003082F02AtanDown ^ 2) 5 1 = q11EdgeS000G003082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G003082F02AtanDown = N3.frac (1377621457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1377621457 : Int) * (1377621457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1897840878786802849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanDown) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F02AtanDown ^ 2) = (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanDown) := pow_two q11EdgeS000G003082F02AtanDown
  have hBridge8 : (q11EdgeS000G003082F02AtanDown ^ 2) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F02AtanDown ^ 2)) = N3.frac (-1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1897840878786802849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F02AtanDown ^ 2)) * q11EdgeS000G003082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082F02AtanDown ^ 2)) * q11EdgeS000G003082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082F02AtanDown ^ 2)) * q11EdgeS000G003082F02AtanH6)) = q11EdgeS000G003082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F02AtanDown ^ 2) 5 0 q11EdgeS000G003082F02AtanH6 q11EdgeS000G003082F02AtanH5 q11EdgeS000G003082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_af1611779c022094 : q11EdgeS000G003082F02AtanH4 = N3.frac (13298166935193011840542295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G003082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F02AtanH4_exact : hsum (-q11EdgeS000G003082F02AtanDown ^ 2) 4 2 = q11EdgeS000G003082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G003082F02AtanDown = N3.frac (1377621457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1377621457 : Int) * (1377621457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1897840878786802849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanDown) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F02AtanDown ^ 2) = (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanDown) := pow_two q11EdgeS000G003082F02AtanDown
  have hBridge8 : (q11EdgeS000G003082F02AtanDown ^ 2) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F02AtanDown ^ 2)) = N3.frac (-1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F02AtanH4 = N3.frac (13298166935193011840542295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_af1611779c022094
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1897840878786802849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1897840878786802849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F02AtanDown ^ 2)) * q11EdgeS000G003082F02AtanH5) = N3.frac (-1897840878786802849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1897840878786802849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298166935193011840542295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082F02AtanDown ^ 2)) * q11EdgeS000G003082F02AtanH5)) = N3.frac (13298166935193011840542295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298166935193011840542295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298166935193011840542295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082F02AtanDown ^ 2)) * q11EdgeS000G003082F02AtanH5)) = q11EdgeS000G003082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F02AtanDown ^ 2) 4 1 q11EdgeS000G003082F02AtanH5 q11EdgeS000G003082F02AtanH4 q11EdgeS000G003082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c6844364f58cf731 : q11EdgeS000G003082F02AtanH3 = N3.frac (144688485431125631119992544392395479194987444765439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G003082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F02AtanH3_exact : hsum (-q11EdgeS000G003082F02AtanDown ^ 2) 3 3 = q11EdgeS000G003082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G003082F02AtanDown = N3.frac (1377621457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1377621457 : Int) * (1377621457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1897840878786802849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanDown) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F02AtanDown ^ 2) = (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanDown) := pow_two q11EdgeS000G003082F02AtanDown
  have hBridge8 : (q11EdgeS000G003082F02AtanDown ^ 2) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F02AtanDown ^ 2)) = N3.frac (-1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F02AtanH3 = N3.frac (144688485431125631119992544392395479194987444765439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c6844364f58cf731
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F02AtanH4 = N3.frac (13298166935193011840542295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_af1611779c022094
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1897840878786802849 : Int) * (13298166935193011840542295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-25237804822540310322006645219964421410998455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F02AtanDown ^ 2)) * q11EdgeS000G003082F02AtanH4) = N3.frac (-25237804822540310322006645219964421410998455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-25237804822540310322006645219964421410998455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688485431125631119992544392395479194987444765439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082F02AtanDown ^ 2)) * q11EdgeS000G003082F02AtanH4)) = N3.frac (144688485431125631119992544392395479194987444765439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688485431125631119992544392395479194987444765439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688485431125631119992544392395479194987444765439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082F02AtanDown ^ 2)) * q11EdgeS000G003082F02AtanH4)) = q11EdgeS000G003082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F02AtanDown ^ 2) 3 2 q11EdgeS000G003082F02AtanH4 q11EdgeS000G003082F02AtanH3 q11EdgeS000G003082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3eab5b87ae86d505 : q11EdgeS000G003082F02AtanH2 = N3.frac (1224423642912808635706280929137774305213408613827592248210253716898075826213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G003082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F02AtanH2_exact : hsum (-q11EdgeS000G003082F02AtanDown ^ 2) 2 4 = q11EdgeS000G003082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G003082F02AtanDown = N3.frac (1377621457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1377621457 : Int) * (1377621457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1897840878786802849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanDown) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F02AtanDown ^ 2) = (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanDown) := pow_two q11EdgeS000G003082F02AtanDown
  have hBridge8 : (q11EdgeS000G003082F02AtanDown ^ 2) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F02AtanDown ^ 2)) = N3.frac (-1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F02AtanH2 = N3.frac (1224423642912808635706280929137774305213408613827592248210253716898075826213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3eab5b87ae86d505
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F02AtanH3 = N3.frac (144688485431125631119992544392395479194987444765439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c6844364f58cf731
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1897840878786802849 : Int) * (144688485431125631119992544392395479194987444765439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-274595722340938988847775413645251007545341442337953603876119541935711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F02AtanDown ^ 2)) * q11EdgeS000G003082F02AtanH3) = N3.frac (-274595722340938988847775413645251007545341442337953603876119541935711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-274595722340938988847775413645251007545341442337953603876119541935711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224423642912808635706280929137774305213408613827592248210253716898075826213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082F02AtanDown ^ 2)) * q11EdgeS000G003082F02AtanH3)) = N3.frac (1224423642912808635706280929137774305213408613827592248210253716898075826213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224423642912808635706280929137774305213408613827592248210253716898075826213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224423642912808635706280929137774305213408613827592248210253716898075826213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082F02AtanDown ^ 2)) * q11EdgeS000G003082F02AtanH3)) = q11EdgeS000G003082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F02AtanDown ^ 2) 2 3 q11EdgeS000G003082F02AtanH3 q11EdgeS000G003082F02AtanH2 q11EdgeS000G003082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a64fa090dbe942ba : q11EdgeS000G003082F02AtanH1 = N3.frac (2467062702727408672183020809078990857371791111298616049062769727002445400526201836375683513994464443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G003082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F02AtanH1_exact : hsum (-q11EdgeS000G003082F02AtanDown ^ 2) 1 5 = q11EdgeS000G003082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G003082F02AtanDown = N3.frac (1377621457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1377621457 : Int) * (1377621457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1897840878786802849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanDown) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F02AtanDown ^ 2) = (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanDown) := pow_two q11EdgeS000G003082F02AtanDown
  have hBridge8 : (q11EdgeS000G003082F02AtanDown ^ 2) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F02AtanDown ^ 2)) = N3.frac (-1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F02AtanH1 = N3.frac (2467062702727408672183020809078990857371791111298616049062769727002445400526201836375683513994464443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a64fa090dbe942ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F02AtanH2 = N3.frac (1224423642912808635706280929137774305213408613827592248210253716898075826213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3eab5b87ae86d505
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1897840878786802849 : Int) * (1224423642912808635706280929137774305213408613827592248210253716898075826213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2323761242472983229261546841834994332612023317900226063330032218382750437998900837696417280837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F02AtanDown ^ 2)) * q11EdgeS000G003082F02AtanH2) = N3.frac (-2323761242472983229261546841834994332612023317900226063330032218382750437998900837696417280837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2323761242472983229261546841834994332612023317900226063330032218382750437998900837696417280837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467062702727408672183020809078990857371791111298616049062769727002445400526201836375683513994464443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082F02AtanDown ^ 2)) * q11EdgeS000G003082F02AtanH2)) = N3.frac (2467062702727408672183020809078990857371791111298616049062769727002445400526201836375683513994464443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467062702727408672183020809078990857371791111298616049062769727002445400526201836375683513994464443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467062702727408672183020809078990857371791111298616049062769727002445400526201836375683513994464443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082F02AtanDown ^ 2)) * q11EdgeS000G003082F02AtanH2)) = q11EdgeS000G003082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F02AtanDown ^ 2) 1 4 q11EdgeS000G003082F02AtanH2 q11EdgeS000G003082F02AtanH1 q11EdgeS000G003082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c00ee18596e43b27 : q11EdgeS000G003082F02AtanH0 = N3.frac (8947491145478690496827527682786833488902228454065371747319133329608171044436066621206894895714435527126095714808622082949733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G003082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F02AtanH0_exact : hsum (-q11EdgeS000G003082F02AtanDown ^ 2) 0 6 = q11EdgeS000G003082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G003082F02AtanDown = N3.frac (1377621457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1377621457 : Int) * (1377621457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1897840878786802849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanDown) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F02AtanDown ^ 2) = (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanDown) := pow_two q11EdgeS000G003082F02AtanDown
  have hBridge8 : (q11EdgeS000G003082F02AtanDown ^ 2) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F02AtanDown ^ 2)) = N3.frac (-1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F02AtanH0 = N3.frac (8947491145478690496827527682786833488902228454065371747319133329608171044436066621206894895714435527126095714808622082949733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c00ee18596e43b27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F02AtanH1 = N3.frac (2467062702727408672183020809078990857371791111298616049062769727002445400526201836375683513994464443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a64fa090dbe942ba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1897840878786802849 : Int) * (2467062702727408672183020809078990857371791111298616049062769727002445400526201836375683513994464443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4682092447766330232248203602655650202118087887724639101340805172965852288118184826253401242058799308776076947981598107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F02AtanDown ^ 2)) * q11EdgeS000G003082F02AtanH1) = N3.frac (-4682092447766330232248203602655650202118087887724639101340805172965852288118184826253401242058799308776076947981598107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4682092447766330232248203602655650202118087887724639101340805172965852288118184826253401242058799308776076947981598107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947491145478690496827527682786833488902228454065371747319133329608171044436066621206894895714435527126095714808622082949733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082F02AtanDown ^ 2)) * q11EdgeS000G003082F02AtanH1)) = N3.frac (8947491145478690496827527682786833488902228454065371747319133329608171044436066621206894895714435527126095714808622082949733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947491145478690496827527682786833488902228454065371747319133329608171044436066621206894895714435527126095714808622082949733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947491145478690496827527682786833488902228454065371747319133329608171044436066621206894895714435527126095714808622082949733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082F02AtanDown ^ 2)) * q11EdgeS000G003082F02AtanH1)) = q11EdgeS000G003082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F02AtanDown ^ 2) 0 5 q11EdgeS000G003082F02AtanH1 q11EdgeS000G003082F02AtanH0 q11EdgeS000G003082F02AtanH1_exact hBridge33
theorem q11EdgeS000G003082F02AtanP0_exact : (q11EdgeS000G003082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G003082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G003082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_13bbf293fa96ee4b : q11EdgeS000G003082F02AtanP1 = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G003082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F02AtanP1_exact : (q11EdgeS000G003082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G003082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G003082F02AtanP1 = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_13bbf293fa96ee4b
  have hBridge2 : q11EdgeS000G003082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082F02AtanDown = N3.frac (1377621457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1377621457 : Int) * (1377621457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1897840878786802849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanDown) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F02AtanDown ^ 2) = (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanDown) := pow_two q11EdgeS000G003082F02AtanDown
  have hBridge10 : (q11EdgeS000G003082F02AtanDown ^ 2) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1897840878786802849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1897840878786802849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F02AtanP0 * (q11EdgeS000G003082F02AtanDown ^ 2)) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1897840878786802849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1897840878786802849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F02AtanP0 * (q11EdgeS000G003082F02AtanDown ^ 2)) = q11EdgeS000G003082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F02AtanDown ^ 2) 0 q11EdgeS000G003082F02AtanP0 q11EdgeS000G003082F02AtanP1 q11EdgeS000G003082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7c0c37f34dcf54c7 : q11EdgeS000G003082F02AtanP2 = N3.frac (3601800001194264104137181567194516801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G003082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F02AtanP2_exact : (q11EdgeS000G003082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G003082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G003082F02AtanP2 = N3.frac (3601800001194264104137181567194516801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7c0c37f34dcf54c7
  have hBridge2 : q11EdgeS000G003082F02AtanP1 = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_13bbf293fa96ee4b
  have hBridge3 : q11EdgeS000G003082F02AtanDown = N3.frac (1377621457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1377621457 : Int) * (1377621457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1897840878786802849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanDown) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F02AtanDown ^ 2) = (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanDown) := pow_two q11EdgeS000G003082F02AtanDown
  have hBridge10 : (q11EdgeS000G003082F02AtanDown ^ 2) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1897840878786802849 : Int) * (1897840878786802849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3601800001194264104137181567194516801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F02AtanP1 * (q11EdgeS000G003082F02AtanDown ^ 2)) = N3.frac (3601800001194264104137181567194516801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3601800001194264104137181567194516801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3601800001194264104137181567194516801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F02AtanP1 * (q11EdgeS000G003082F02AtanDown ^ 2)) = q11EdgeS000G003082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F02AtanDown ^ 2) 1 q11EdgeS000G003082F02AtanP1 q11EdgeS000G003082F02AtanP2 q11EdgeS000G003082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cc7424754d00dba6 : q11EdgeS000G003082F02AtanP3 = N3.frac (6835643279480829738427442497523424906294522034205166049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G003082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F02AtanP3_exact : (q11EdgeS000G003082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G003082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G003082F02AtanP3 = N3.frac (6835643279480829738427442497523424906294522034205166049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc7424754d00dba6
  have hBridge2 : q11EdgeS000G003082F02AtanP2 = N3.frac (3601800001194264104137181567194516801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7c0c37f34dcf54c7
  have hBridge3 : q11EdgeS000G003082F02AtanDown = N3.frac (1377621457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1377621457 : Int) * (1377621457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1897840878786802849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanDown) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F02AtanDown ^ 2) = (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanDown) := pow_two q11EdgeS000G003082F02AtanDown
  have hBridge10 : (q11EdgeS000G003082F02AtanDown ^ 2) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3601800001194264104137181567194516801 : Int) * (1897840878786802849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6835643279480829738427442497523424906294522034205166049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F02AtanP2 * (q11EdgeS000G003082F02AtanDown ^ 2)) = N3.frac (6835643279480829738427442497523424906294522034205166049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6835643279480829738427442497523424906294522034205166049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6835643279480829738427442497523424906294522034205166049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F02AtanP2 * (q11EdgeS000G003082F02AtanDown ^ 2)) = q11EdgeS000G003082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F02AtanDown ^ 2) 2 q11EdgeS000G003082F02AtanP2 q11EdgeS000G003082F02AtanP3 q11EdgeS000G003082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_620e4b6bc2d6c152 : q11EdgeS000G003082F02AtanP4 = N3.frac (12972963248603000901988867887873006086564169584496366336175851119871273601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G003082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F02AtanP4_exact : (q11EdgeS000G003082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G003082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G003082F02AtanP4 = N3.frac (12972963248603000901988867887873006086564169584496366336175851119871273601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_620e4b6bc2d6c152
  have hBridge2 : q11EdgeS000G003082F02AtanP3 = N3.frac (6835643279480829738427442497523424906294522034205166049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc7424754d00dba6
  have hBridge3 : q11EdgeS000G003082F02AtanDown = N3.frac (1377621457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1377621457 : Int) * (1377621457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1897840878786802849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanDown) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F02AtanDown ^ 2) = (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanDown) := pow_two q11EdgeS000G003082F02AtanDown
  have hBridge10 : (q11EdgeS000G003082F02AtanDown ^ 2) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6835643279480829738427442497523424906294522034205166049 : Int) * (1897840878786802849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (12972963248603000901988867887873006086564169584496366336175851119871273601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F02AtanP3 * (q11EdgeS000G003082F02AtanDown ^ 2)) = N3.frac (12972963248603000901988867887873006086564169584496366336175851119871273601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12972963248603000901988867887873006086564169584496366336175851119871273601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (12972963248603000901988867887873006086564169584496366336175851119871273601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F02AtanP3 * (q11EdgeS000G003082F02AtanDown ^ 2)) = q11EdgeS000G003082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F02AtanDown ^ 2) 3 q11EdgeS000G003082F02AtanP3 q11EdgeS000G003082F02AtanP4 q11EdgeS000G003082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d017aad0440e25ac : q11EdgeS000G003082F02AtanP5 = N3.frac (24620619972197615949238481358181322444287381346684508325658507715184632564014620260525289249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G003082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F02AtanP5_exact : (q11EdgeS000G003082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G003082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G003082F02AtanP5 = N3.frac (24620619972197615949238481358181322444287381346684508325658507715184632564014620260525289249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d017aad0440e25ac
  have hBridge2 : q11EdgeS000G003082F02AtanP4 = N3.frac (12972963248603000901988867887873006086564169584496366336175851119871273601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_620e4b6bc2d6c152
  have hBridge3 : q11EdgeS000G003082F02AtanDown = N3.frac (1377621457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1377621457 : Int) * (1377621457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1897840878786802849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanDown) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F02AtanDown ^ 2) = (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanDown) := pow_two q11EdgeS000G003082F02AtanDown
  have hBridge10 : (q11EdgeS000G003082F02AtanDown ^ 2) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12972963248603000901988867887873006086564169584496366336175851119871273601 : Int) * (1897840878786802849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (24620619972197615949238481358181322444287381346684508325658507715184632564014620260525289249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F02AtanP4 * (q11EdgeS000G003082F02AtanDown ^ 2)) = N3.frac (24620619972197615949238481358181322444287381346684508325658507715184632564014620260525289249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24620619972197615949238481358181322444287381346684508325658507715184632564014620260525289249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (24620619972197615949238481358181322444287381346684508325658507715184632564014620260525289249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F02AtanP4 * (q11EdgeS000G003082F02AtanDown ^ 2)) = q11EdgeS000G003082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F02AtanDown ^ 2) 4 q11EdgeS000G003082F02AtanP4 q11EdgeS000G003082F02AtanP5 q11EdgeS000G003082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_594b806db0605b29 : q11EdgeS000G003082F02AtanP6 = N3.frac (46726019044311432980880947912066149983917923857065505088086880065148110668792647582456781788160540439662270401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G003082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F02AtanP6_exact : (q11EdgeS000G003082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G003082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G003082F02AtanP6 = N3.frac (46726019044311432980880947912066149983917923857065505088086880065148110668792647582456781788160540439662270401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_594b806db0605b29
  have hBridge2 : q11EdgeS000G003082F02AtanP5 = N3.frac (24620619972197615949238481358181322444287381346684508325658507715184632564014620260525289249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d017aad0440e25ac
  have hBridge3 : q11EdgeS000G003082F02AtanDown = N3.frac (1377621457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1377621457 : Int) * (1377621457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1897840878786802849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanDown) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F02AtanDown ^ 2) = (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanDown) := pow_two q11EdgeS000G003082F02AtanDown
  have hBridge10 : (q11EdgeS000G003082F02AtanDown ^ 2) = N3.frac (1897840878786802849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24620619972197615949238481358181322444287381346684508325658507715184632564014620260525289249 : Int) * (1897840878786802849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (46726019044311432980880947912066149983917923857065505088086880065148110668792647582456781788160540439662270401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F02AtanP5 * (q11EdgeS000G003082F02AtanDown ^ 2)) = N3.frac (46726019044311432980880947912066149983917923857065505088086880065148110668792647582456781788160540439662270401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46726019044311432980880947912066149983917923857065505088086880065148110668792647582456781788160540439662270401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (46726019044311432980880947912066149983917923857065505088086880065148110668792647582456781788160540439662270401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F02AtanP5 * (q11EdgeS000G003082F02AtanDown ^ 2)) = q11EdgeS000G003082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F02AtanDown ^ 2) 5 q11EdgeS000G003082F02AtanP5 q11EdgeS000G003082F02AtanP6 q11EdgeS000G003082F02AtanP5_exact hBridge19
def q11EdgeS000G003082F02AtanSeries : QI := ⟨((193719875461906898560037178813210041377728928573723278468862144962940511297696734382201660795587925318655423566146216372811895605607622418428046134925991122023 : Rat) / (45045 * 2 ^ 520)), ((193719875602526062009021048875794089039851516215112944388817688174091661073114574605770494340672859862630233729592465627656917744033024740738642683180240300953 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G003082F02AtanShifted : QI := ⟨((193719875461906898560037178813210041377728928573723278468862144962940511297696734382201660795587925318655423566146216372811895605607622418428046134925991122023 : Rat) / (45045 * 2 ^ 520)), ((193719875602526062009021048875794089039851516215112944388817688174091661073114574605770494340672859862630233729592465627656917744033024740738642683180240300953 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G003082F02AtanPositive : QI := ⟨((4628579682293308529404150666626931885427332265983576303086253637725001724044621708416966350704439123818632243370926963760668719874477527465729786021791480949421604765520999307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4628579682295990627110412223186762404801998897517732016350713435125448408504133500724268841230361011725920347575055883368350486441803091668000598941825361940981081479863749749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G003082F02AtanValue : QI := ⟨((1725731205441 : Rat) / 1099511627776), ((1725731205443 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_29ff1605ec27ce9f : q11EdgeS000G003082F02AtanSeries.lo = N3.frac (193719875461906898560037178813210041377728928573723278468862144962940511297696734382201660795587925318655423566146216372811895605607622418428046134925991122023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_03a3735e0f87ad39 : q11EdgeS000G003082F02AtanSeries.hi = N3.frac (193719875602526062009021048875794089039851516215112944388817688174091661073114574605770494340672859862630233729592465627656917744033024740738642683180240300953) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F02AtanSeries_exact : atser q11EdgeS000G003082F02AtanRatio = q11EdgeS000G003082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G003082F02AtanRatio q11EdgeS000G003082F02AtanDown q11EdgeS000G003082F02AtanUp q11EdgeS000G003082F02AtanH0 q11EdgeS000G003082F02AtanP6 q11EdgeS000G003082F02AtanSeries
    q11EdgeS000G003082F02AtanDown_exact q11EdgeS000G003082F02AtanUp_exact q11EdgeS000G003082F02AtanH0_exact q11EdgeS000G003082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F02AtanDown = N3.frac (1377621457) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G003082F02AtanUp = N3.frac (688810729) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G003082F02AtanH0 = N3.frac (8947491145478690496827527682786833488902228454065371747319133329608171044436066621206894895714435527126095714808622082949733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c00ee18596e43b27
  have hBridge7 : q11EdgeS000G003082F02AtanP6 = N3.frac (46726019044311432980880947912066149983917923857065505088086880065148110668792647582456781788160540439662270401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_594b806db0605b29
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (1377621457 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1377621457 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G003082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1377621457 : Int) * (8947491145478690496827527682786833488902228454065371747319133329608171044436066621206894895714435527126095714808622082949733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (12326255788328952564691592564068631371397881293436394999788420301512069833341225842056109644679983726812015001356110430075586033220981 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanH0) = N3.frac (12326255788328952564691592564068631371397881293436394999788420301512069833341225842056109644679983726812015001356110430075586033220981) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1377621457 : Int) * (46726019044311432980880947912066149983917923857065505088086880065148110668792647582456781788160540439662270401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (64370766435634063864879064606161677421225536832385640863891161057933595140339371593431639366536789070394957537753594257 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanP6) = N3.frac (64370766435634063864879064606161677421225536832385640863891161057933595140339371593431639366536789070394957537753594257) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (64370766435634063864879064606161677421225536832385640863891161057933595140339371593431639366536789070394957537753594257 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (64370766435634063864879064606161677421225536832385640863891161057933595140339371593431639366536789070394957537753594257 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanP6) / (13 : Rat)) = N3.frac (64370766435634063864879064606161677421225536832385640863891161057933595140339371593431639366536789070394957537753594257) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((12326255788328952564691592564068631371397881293436394999788420301512069833341225842056109644679983726812015001356110430075586033220981 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (64370766435634063864879064606161677421225536832385640863891161057933595140339371593431639366536789070394957537753594257 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (193719875461906898560037178813210041377728928573723278468862144962940511297696734382201660795587925318655423566146216372811895605607622418428046134925991122023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanH0) - ((q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanP6) / (13 : Rat))) = N3.frac (193719875461906898560037178813210041377728928573723278468862144962940511297696734382201660795587925318655423566146216372811895605607622418428046134925991122023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((12326255788328952564691592564068631371397881293436394999788420301512069833341225842056109644679983726812015001356110430075586033220981 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (64370766435634063864879064606161677421225536832385640863891161057933595140339371593431639366536789070394957537753594257 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (193719875461906898560037178813210041823818339972667341052474062683640935826789704630634151982353671450135237888698061515293156415707570676265101871558399323033 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanH0) + ((q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanP6) / (13 : Rat))) = N3.frac (193719875461906898560037178813210041823818339972667341052474062683640935826789704630634151982353671450135237888698061515293156415707570676265101871558399323033) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((688810729 : Int) * 1099511627776 - (1377621457 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G003082F02AtanUp - q11EdgeS000G003082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((193719875461906898560037178813210041823818339972667341052474062683640935826789704630634151982353671450135237888698061515293156415707570676265101871558399323033 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (193719875602526062009021048875794089039851516215112944388817688174091661073114574605770494340672859862630233729592465627656917744033024740738642683180240300953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanH0) + ((q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G003082F02AtanUp - q11EdgeS000G003082F02AtanDown)) = N3.frac (193719875602526062009021048875794089039851516215112944388817688174091661073114574605770494340672859862630233729592465627656917744033024740738642683180240300953) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G003082F02AtanSeries.lo = N3.frac (193719875461906898560037178813210041377728928573723278468862144962940511297696734382201660795587925318655423566146216372811895605607622418428046134925991122023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29ff1605ec27ce9f
  have hBridge52 : q11EdgeS000G003082F02AtanSeries.hi = N3.frac (193719875602526062009021048875794089039851516215112944388817688174091661073114574605770494340672859862630233729592465627656917744033024740738642683180240300953) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03a3735e0f87ad39
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (193719875461906898560037178813210041377728928573723278468862144962940511297696734382201660795587925318655423566146216372811895605607622418428046134925991122023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (193719875461906898560037178813210041377728928573723278468862144962940511297696734382201660795587925318655423566146216372811895605607622418428046134925991122023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanH0) - ((q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanP6) / (13 : Rat))) = q11EdgeS000G003082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (193719875602526062009021048875794089039851516215112944388817688174091661073114574605770494340672859862630233729592465627656917744033024740738642683180240300953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (193719875602526062009021048875794089039851516215112944388817688174091661073114574605770494340672859862630233729592465627656917744033024740738642683180240300953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanH0) + ((q11EdgeS000G003082F02AtanDown * q11EdgeS000G003082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G003082F02AtanUp - q11EdgeS000G003082F02AtanDown)) = q11EdgeS000G003082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9ba4e0ae0bef3743 : q11EdgeS000G003082F02AtanShifted.lo = N3.frac (193719875461906898560037178813210041377728928573723278468862144962940511297696734382201660795587925318655423566146216372811895605607622418428046134925991122023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b8850a59982b08fc : q11EdgeS000G003082F02AtanShifted.hi = N3.frac (193719875602526062009021048875794089039851516215112944388817688174091661073114574605770494340672859862630233729592465627656917744033024740738642683180240300953) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F02AtanShifted_exact : atanS q11EdgeS000G003082F02AtanReduced = q11EdgeS000G003082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G003082F02AtanReduced q11EdgeS000G003082F02AtanRatio q11EdgeS000G003082F02AtanIndex q11EdgeS000G003082F02AtanSeries q11EdgeS000G003082F02AtanShifted
    q11EdgeS000G003082F02AtanIndex_exact q11EdgeS000G003082F02AtanRatio_exact q11EdgeS000G003082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F02AtanSeries.lo = N3.frac (193719875461906898560037178813210041377728928573723278468862144962940511297696734382201660795587925318655423566146216372811895605607622418428046134925991122023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29ff1605ec27ce9f
  have hBridge5 : q11EdgeS000G003082F02AtanSeries.hi = N3.frac (193719875602526062009021048875794089039851516215112944388817688174091661073114574605770494340672859862630233729592465627656917744033024740738642683180240300953) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03a3735e0f87ad39
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (193719875461906898560037178813210041377728928573723278468862144962940511297696734382201660795587925318655423566146216372811895605607622418428046134925991122023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (193719875461906898560037178813210041377728928573723278468862144962940511297696734382201660795587925318655423566146216372811895605607622418428046134925991122023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G003082F02AtanSeries.lo) = N3.frac (193719875461906898560037178813210041377728928573723278468862144962940511297696734382201660795587925318655423566146216372811895605607622418428046134925991122023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (193719875602526062009021048875794089039851516215112944388817688174091661073114574605770494340672859862630233729592465627656917744033024740738642683180240300953 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (193719875602526062009021048875794089039851516215112944388817688174091661073114574605770494340672859862630233729592465627656917744033024740738642683180240300953 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G003082F02AtanSeries.hi) = N3.frac (193719875602526062009021048875794089039851516215112944388817688174091661073114574605770494340672859862630233729592465627656917744033024740738642683180240300953) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G003082F02AtanShifted.lo = N3.frac (193719875461906898560037178813210041377728928573723278468862144962940511297696734382201660795587925318655423566146216372811895605607622418428046134925991122023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ba4e0ae0bef3743
  have hBridge17 : q11EdgeS000G003082F02AtanShifted.hi = N3.frac (193719875602526062009021048875794089039851516215112944388817688174091661073114574605770494340672859862630233729592465627656917744033024740738642683180240300953) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8850a59982b08fc
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (193719875461906898560037178813210041377728928573723278468862144962940511297696734382201660795587925318655423566146216372811895605607622418428046134925991122023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (193719875461906898560037178813210041377728928573723278468862144962940511297696734382201660795587925318655423566146216372811895605607622418428046134925991122023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G003082F02AtanSeries.lo) = q11EdgeS000G003082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (193719875602526062009021048875794089039851516215112944388817688174091661073114574605770494340672859862630233729592465627656917744033024740738642683180240300953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (193719875602526062009021048875794089039851516215112944388817688174091661073114574605770494340672859862630233729592465627656917744033024740738642683180240300953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G003082F02AtanSeries.hi) = q11EdgeS000G003082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G003082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a7f523add2b0250e : q11EdgeS000G003082F02AtanPositive.lo = N3.frac (4628579682293308529404150666626931885427332265983576303086253637725001724044621708416966350704439123818632243370926963760668719874477527465729786021791480949421604765520999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4bba0b48c1e43671 : q11EdgeS000G003082F02AtanPositive.hi = N3.frac (4628579682295990627110412223186762404801998897517732016350713435125448408504133500724268841230361011725920347575055883368350486441803091668000598941825361940981081479863749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F02AtanPositive_exact : atanP q11EdgeS000G003082F02AtanMagnitude = q11EdgeS000G003082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G003082F02AtanMagnitude q11EdgeS000G003082F02AtanReduced q11EdgeS000G003082F02AtanShifted q11EdgeS000G003082F02AtanPositive
    q11EdgeS000G003082F02AtanReduced_exact q11EdgeS000G003082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F02AtanMagnitude = N3.frac (24532084667938235528021) (30737215850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt7 : (1 : Int) * 30737215850000000000 < (24532084667938235528021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24501347452088235528020 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G003082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G003082F02AtanShifted.lo = N3.frac (193719875461906898560037178813210041377728928573723278468862144962940511297696734382201660795587925318655423566146216372811895605607622418428046134925991122023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ba4e0ae0bef3743
  have hBridge24 : q11EdgeS000G003082F02AtanShifted.hi = N3.frac (193719875602526062009021048875794089039851516215112944388817688174091661073114574605770494340672859862630233729592465627656917744033024740738642683180240300953) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8850a59982b08fc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (193719875602526062009021048875794089039851516215112944388817688174091661073114574605770494340672859862630233729592465627656917744033024740738642683180240300953 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4628579682293308529404150666626931885427332265983576303086253637725001724044621708416966350704439123818632243370926963760668719874477527465729786021791480949421604765520999307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082F02AtanShifted.hi) = N3.frac (4628579682293308529404150666626931885427332265983576303086253637725001724044621708416966350704439123818632243370926963760668719874477527465729786021791480949421604765520999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (193719875461906898560037178813210041377728928573723278468862144962940511297696734382201660795587925318655423566146216372811895605607622418428046134925991122023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4628579682295990627110412223186762404801998897517732016350713435125448408504133500724268841230361011725920347575055883368350486441803091668000598941825361940981081479863749749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082F02AtanShifted.lo) = N3.frac (4628579682295990627110412223186762404801998897517732016350713435125448408504133500724268841230361011725920347575055883368350486441803091668000598941825361940981081479863749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G003082F02AtanPositive.lo = N3.frac (4628579682293308529404150666626931885427332265983576303086253637725001724044621708416966350704439123818632243370926963760668719874477527465729786021791480949421604765520999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7f523add2b0250e
  have hBridge46 : q11EdgeS000G003082F02AtanPositive.hi = N3.frac (4628579682295990627110412223186762404801998897517732016350713435125448408504133500724268841230361011725920347575055883368350486441803091668000598941825361940981081479863749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4bba0b48c1e43671
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4628579682293308529404150666626931885427332265983576303086253637725001724044621708416966350704439123818632243370926963760668719874477527465729786021791480949421604765520999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4628579682293308529404150666626931885427332265983576303086253637725001724044621708416966350704439123818632243370926963760668719874477527465729786021791480949421604765520999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082F02AtanShifted.hi) = q11EdgeS000G003082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4628579682295990627110412223186762404801998897517732016350713435125448408504133500724268841230361011725920347575055883368350486441803091668000598941825361940981081479863749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4628579682295990627110412223186762404801998897517732016350713435125448408504133500724268841230361011725920347575055883368350486441803091668000598941825361940981081479863749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082F02AtanShifted.lo) = q11EdgeS000G003082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G003082F02AtanValue_exact : atanI q11EdgeS000G003082F02AtanArgument = q11EdgeS000G003082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G003082F02AtanArgument q11EdgeS000G003082F02AtanMagnitude q11EdgeS000G003082F02AtanPositive q11EdgeS000G003082F02AtanValue
    q11EdgeS000G003082F02AtanMagnitude_exact q11EdgeS000G003082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F02AtanArgument = N3.frac (24532084667938235528021) (30737215850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt7 : (0 : Int) * 30737215850000000000 ≤ (24532084667938235528021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24532084667938235528021 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G003082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082F02AtanPositive.lo = N3.frac (4628579682293308529404150666626931885427332265983576303086253637725001724044621708416966350704439123818632243370926963760668719874477527465729786021791480949421604765520999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7f523add2b0250e
  have hBridge10 : q11EdgeS000G003082F02AtanPositive.hi = N3.frac (4628579682295990627110412223186762404801998897517732016350713435125448408504133500724268841230361011725920347575055883368350486441803091668000598941825361940981081479863749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4bba0b48c1e43671
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1725731205441 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4628579682293308529404150666626931885427332265983576303086253637725001724044621708416966350704439123818632243370926963760668719874477527465729786021791480949421604765520999307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2086100779786138958140655388723542570846841129492331790150630056678597955978078644120785853618841637612508122436190022557465294522751067038612592542412847040112748749737951232 rfl
  have hInt13 : (4628579682293308529404150666626931885427332265983576303086253637725001724044621708416966350704439123818632243370926963760668719874477527465729786021791480949421604765520999307 : Int) * 1099511627776 < ((1725731205441 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 862896818867495252554227209148441505385131689787865278694867136839208981202892662373552172557565417564725691294328845414738531899437083563131077962855991359887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G003082F02AtanPositive.lo) = N3.frac (1725731205441) 1099511627776 := root129_rdn_cert (1725731205441 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1725731205443 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4628579682295990627110412223186762404801998897517732016350713435125448408504133500724268841230361011725920347575055883368350486441803091668000598941825361940981081479863749749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2086100795998424708156517883174772150085228743468641330381440202740844544866503507401641123411788209718171686704093626820648459076939345718093132137369167545878453218101428223 rfl
  have hInt17 : (4628579682295990627110412223186762404801998897517732016350713435125448408504133500724268841230361011725920347575055883368350486441803091668000598941825361940981081479863749749 : Int) * 1099511627776 ≤ (1725731205443 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 862896802655209502538364714697211926146744075811555738464056990776962392314467799092696902764618845459062127026425241151555367345248804883650538367899670854121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G003082F02AtanPositive.hi) = N3.frac (1725731205443) 1099511627776 := root129_rup_cert (1725731205443 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G003082F02AtanValue.lo = N3.frac (1725731205441) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G003082F02AtanValue.hi = N3.frac (1725731205443) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1725731205441 : Int) * 1099511627776 = (1725731205441 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G003082F02AtanPositive.lo) = q11EdgeS000G003082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1725731205443 : Int) * 1099511627776 = (1725731205443 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G003082F02AtanPositive.hi) = q11EdgeS000G003082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G003082F02 : EV := ⟨⟨((3196336316401 : Rat) / 1099511627776), ((3196336316507 : Rat) / 1099511627776)⟩, ⟨((3497628962761 : Rat) / 2199023255552), ((874407240701 : Rat) / 549755813888)⟩, ⟨((1725731205441 : Rat) / 1099511627776), ((1725731205443 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G003082F02AtU_exact : edge q11EdgeS000G003082F02U q11EdgeS000G003082Y = q11EdgeS000G003082F02 := by
  refine q11Edge082_exact q11EdgeS000G003082F02U q11EdgeS000G003082Y q11EdgeS000G003082F02LogArgument q11EdgeS000G003082F02AtanArgument q11EdgeS000G003082F02LogValue q11EdgeS000G003082F02AtanValue q11EdgeS000G003082F02
    q11EdgeS000G003082F02LogArgument_exact q11EdgeS000G003082F02AtanArgument_exact q11EdgeS000G003082F02LogValue_exact q11EdgeS000G003082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F02U = N3.frac (24532084667938235528021) (5000036031976438645000) := rfl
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
  have hInt18 : (0 : Int) * 5000036031976438645000 ≤ (24532084667938235528021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24532084667938235528021 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G003082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000007206395287729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000007206395287728 rfl
  have hInt22 : (0 : Int) * 1000007206395287729 ≤ (6147443170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6147443170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G003082F02LogValue.lo = N3.frac (3497628962761) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G003082F02LogValue.hi = N3.frac (874407240701) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3497628962761 : Int) * (2199023255552 : Int) = (3497628962761 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F02LogValue.lo) = N3.frac (3497628962761) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (874407240701 : Int) * (549755813888 : Int) = (874407240701 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F02LogValue.hi) = N3.frac (874407240701) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G003082F02AtanValue.lo = N3.frac (1725731205441) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G003082F02AtanValue.hi = N3.frac (1725731205443) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3497628962761 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298605707209 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F02LogValue.lo) - (1 : Rat)) = N3.frac (1298605707209) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24532084667938235528021 : Int) * (1298605707209 : Int) * (10995195512914132082086683607040000 : Int) = (31857505159518998275797320241203389 : Int) * 5000036031976438645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F02LogValue.lo) - (1 : Rat))) = N3.frac (31857505159518998275797320241203389) (10995195512914132082086683607040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6147443170000000 : Int) * (1725731205441 : Int) * (8589996494464165689130221568 : Int) = (82881519626126111624765625 : Int) * 1000007206395287729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G003082Y * q11EdgeS000G003082F02AtanValue.lo) = N3.frac (82881519626126111624765625) (8589996494464165689130221568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31857505159518998275797320241203389 : Int) * 8589996494464165689130221568 + (82881519626126111624765625 : Int) * 10995195512914132082086683607040000) * (10995195512914132082086683607040000 : Int) = (31963593504640439698677020241203389 : Int) * 10995195512914132082086683607040000 * 8589996494464165689130221568 := rfl
  have hBridge57 : ((q11EdgeS000G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F02AtanValue.lo)) = N3.frac (31963593504640439698677020241203389) (10995195512914132082086683607040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((874407240701 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (324651426813 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F02LogValue.hi) - (1 : Rat)) = N3.frac (324651426813) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748798878228533020521670901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24532084667938235528021 : Int) * (324651426813 : Int) * (2748798878228533020521670901760000 : Int) = (7964376290143469479129666092227073 : Int) * 5000036031976438645000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F02LogValue.hi) - (1 : Rat))) = N3.frac (7964376290143469479129666092227073) (2748798878228533020521670901760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6147443170000000 : Int) * (1725731205443 : Int) * (8589996494464165689130221568 : Int) = (82881519626222165424296875 : Int) * 1000007206395287729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G003082Y * q11EdgeS000G003082F02AtanValue.hi) = N3.frac (82881519626222165424296875) (8589996494464165689130221568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748798878228533020521670901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748798878228533020521670901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7964376290143469479129666092227073 : Int) * 8589996494464165689130221568 + (82881519626222165424296875 : Int) * 2748798878228533020521670901760000) * (2748798878228533020521670901760000 : Int) = (7990898376423860572065441092227073 : Int) * 2748798878228533020521670901760000 * 8589996494464165689130221568 := rfl
  have hBridge77 : ((q11EdgeS000G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F02AtanValue.hi)) = N3.frac (7990898376423860572065441092227073) (2748798878228533020521670901760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995195512914132082086683607040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3196336316401 : Int) * 10995195512914132082086683607040000 ≤ (31963593504640439698677020241203389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 829698415814640990252993414692864 rfl
  have hInt80 : (31963593504640439698677020241203389 : Int) * 1099511627776 < ((3196336316401 : Int)+1) * 10995195512914132082086683607040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10165497097099491091833690192347135 rfl
  have hBridge81 : (rdn ((q11EdgeS000G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F02AtanValue.lo))) = N3.frac (3196336316401) 1099511627776 := root129_rdn_cert (3196336316401 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748798878228533020521670901760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3196336316507 : Int)-1) * 2748798878228533020521670901760000 < (7990898376423860572065441092227073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1580446035512013030106582795419647 rfl
  have hInt84 : (7990898376423860572065441092227073 : Int) * 1099511627776 ≤ (3196336316507 : Int) * 2748798878228533020521670901760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1168352842716519990415088106340352 rfl
  have hBridge85 : (rup ((q11EdgeS000G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F02AtanValue.hi))) = N3.frac (3196336316507) 1099511627776 := root129_rup_cert (3196336316507 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G003082F02.g.lo = N3.frac (3196336316401) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3196336316401 : Int) * 1099511627776 = (3196336316401 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F02AtanValue.lo))) = q11EdgeS000G003082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G003082F02.g.hi = N3.frac (3196336316507) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3196336316507 : Int) * 1099511627776 = (3196336316507 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F02AtanValue.hi))) = q11EdgeS000G003082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G003082F02.l.lo = N3.frac (3497628962761) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3497628962761 : Int) * 2199023255552 = (3497628962761 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F02LogValue.lo) = q11EdgeS000G003082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G003082F02.l.hi = N3.frac (874407240701) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (874407240701 : Int) * 549755813888 = (874407240701 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F02LogValue.hi) = q11EdgeS000G003082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G003082F02.a.lo = N3.frac (1725731205441) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1725731205441 : Int) * 1099511627776 = (1725731205441 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G003082F02AtanValue.lo = q11EdgeS000G003082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G003082F02.a.hi = N3.frac (1725731205443) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1725731205443 : Int) * 1099511627776 = (1725731205443 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G003082F02AtanValue.hi = q11EdgeS000G003082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G003082F02_exact : edge (q11EdgeS000G003082X + frequencyEdge 2) q11EdgeS000G003082Y = q11EdgeS000G003082F02 := by
  rw [q11EdgeS000G003082F02U_exact]
  exact q11EdgeS000G003082F02AtU_exact

end Li2Lean.P0.Q11Data
end
