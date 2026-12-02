/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G027.Coordinates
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
def q11EdgeS001G027082F04U : Rat := ((2161899918935199129229 : Rat) / 313339100403512605000)
def q11EdgeS001G027082F04LogArgument : Rat := ((4675186361500164457674946667754679842134441 : Rat) / 98181391841682553141533422393886025000000)
def q11EdgeS001G027082F04AtanArgument : Rat := ((2161899918935199129229 : Rat) / 37082367887500000000)
theorem q11EdgeS001G027082F04U_exact : q11EdgeS001G027082X + frequencyEdge 4 = q11EdgeS001G027082F04U := by
  have hBridge1 : q11EdgeS001G027082X = N3.frac (751873967119392406729) (313339100403512605000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751873967119392406729 : Int) * 2 + (9 : Int) * 313339100403512605000) * (313339100403512605000 : Int) = (2161899918935199129229 : Int) * 313339100403512605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G027082X + frequencyEdge 4) = N3.frac (2161899918935199129229) (313339100403512605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G027082F04U = N3.frac (2161899918935199129229) (313339100403512605000) := rfl
  have hInt9 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2161899918935199129229 : Int) * 313339100403512605000 = (2161899918935199129229 : Int) * 313339100403512605000 := rfl
  have hBridge12 : (q11EdgeS001G027082X + frequencyEdge 4) = q11EdgeS001G027082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G027082F04LogArgument_exact : q11EdgeS001G027082F04U ^ 2 + q11EdgeS001G027082Y ^ 2 = q11EdgeS001G027082F04LogArgument := by
  have hBridge1 : q11EdgeS001G027082F04U = N3.frac (2161899918935199129229) (313339100403512605000) := rfl
  have hInt2 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2161899918935199129229 : Int) * (2161899918935199129229 : Int) * (98181391841682553141533422393886025000000 : Int) = (4673811259492020566462290417754679842134441 : Int) * 313339100403512605000 * 313339100403512605000 := rfl
  have hBridge6 : (q11EdgeS001G027082F04U * q11EdgeS001G027082F04U) = N3.frac (4673811259492020566462290417754679842134441) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F04U ^ 2) = (q11EdgeS001G027082F04U * q11EdgeS001G027082F04U) := pow_two q11EdgeS001G027082F04U
  have hBridge8 : (q11EdgeS001G027082F04U ^ 2) = N3.frac (4673811259492020566462290417754679842134441) (98181391841682553141533422393886025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
  have hInt10 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3927255673667302125661336895755441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7416473577500000 : Int) * (7416473577500000 : Int) * (3927255673667302125661336895755441 : Int) = (55004080325755648506250000000000 : Int) * 62667820080702521 * 62667820080702521 := rfl
  have hBridge14 : (q11EdgeS001G027082Y * q11EdgeS001G027082Y) = N3.frac (55004080325755648506250000000000) (3927255673667302125661336895755441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G027082Y ^ 2) = (q11EdgeS001G027082Y * q11EdgeS001G027082Y) := pow_two q11EdgeS001G027082Y
  have hBridge16 : (q11EdgeS001G027082Y ^ 2) = N3.frac (55004080325755648506250000000000) (3927255673667302125661336895755441) := hBridge15.trans hBridge14
  have hInt17 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3927255673667302125661336895755441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4673811259492020566462290417754679842134441 : Int) * 3927255673667302125661336895755441 + (55004080325755648506250000000000 : Int) * 98181391841682553141533422393886025000000) * (98181391841682553141533422393886025000000 : Int) = (4675186361500164457674946667754679842134441 : Int) * 98181391841682553141533422393886025000000 * 3927255673667302125661336895755441 := rfl
  have hBridge21 : ((q11EdgeS001G027082F04U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = N3.frac (4675186361500164457674946667754679842134441) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G027082F04LogArgument = N3.frac (4675186361500164457674946667754679842134441) (98181391841682553141533422393886025000000) := rfl
  have hInt23 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4675186361500164457674946667754679842134441 : Int) * 98181391841682553141533422393886025000000 = (4675186361500164457674946667754679842134441 : Int) * 98181391841682553141533422393886025000000 := rfl
  have hBridge26 : ((q11EdgeS001G027082F04U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = q11EdgeS001G027082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G027082F04AtanArgument_exact : q11EdgeS001G027082F04U / q11EdgeS001G027082Y = q11EdgeS001G027082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G027082F04U = N3.frac (2161899918935199129229) (313339100403512605000) := rfl
  have hBridge2 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7416473577500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2161899918935199129229 : Int) * 62667820080702521 * (37082367887500000000 : Int) = (2161899918935199129229 : Int) * 313339100403512605000 * (7416473577500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G027082F04U / q11EdgeS001G027082Y) = N3.frac (2161899918935199129229) (37082367887500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G027082F04AtanArgument = N3.frac (2161899918935199129229) (37082367887500000000) := rfl
  have hInt10 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2161899918935199129229 : Int) * 37082367887500000000 = (2161899918935199129229 : Int) * 37082367887500000000 := rfl
  have hBridge13 : (q11EdgeS001G027082F04U / q11EdgeS001G027082Y) = q11EdgeS001G027082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G027082F04LogK : Int := 6
def q11EdgeS001G027082F04LogDown : Rat := ((409034179465 : Rat) / 549755813888)
def q11EdgeS001G027082F04LogUp : Rat := ((818068358931 : Rat) / 1099511627776)
def q11EdgeS001G027082F04LogY : Rat := ((-140721634423 : Rat) / 958789993353)
theorem q11EdgeS001G027082F04LogK_exact : logRed q11EdgeS001G027082F04LogArgument = q11EdgeS001G027082F04LogK := by
  have hBridge1 : q11EdgeS001G027082F04LogArgument = N3.frac (4675186361500164457674946667754679842134441) (98181391841682553141533422393886025000000) := rfl
  have hInt2 : (98181391841682553141533422393886025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-38880515804010560237462802893021616844839 : Int) * 4675186361500164457674946667754679842134441 + (1851406399983733239046353672592463185991347 : Int) * 98181391841682553141533422393886025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G027082F04LogArgument.num = (4675186361500164457674946667754679842134441 : Int) ∧ q11EdgeS001G027082F04LogArgument.den = (98181391841682553141533422393886025000000 : Nat) := N3.canonical hInt2 (-38880515804010560237462802893021616844839) (1851406399983733239046353672592463185991347) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4675186361500164457674946667754679842134441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4675186361500164457674946667754679842134441 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4675186361500164457674946667754679842134441 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98181391841682553141533422393886025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98181391841682553141533422393886025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98181391841682553141533422393886025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3141804538933841700529069516604352800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4675186361500164457674946667754679842134441 : Int) * 1 * (3141804538933841700529069516604352800000000 : Int) = (4675186361500164457674946667754679842134441 : Int) * 98181391841682553141533422393886025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G027082F04LogArgument / pow2z (5 : Int)) = N3.frac (4675186361500164457674946667754679842134441) (3141804538933841700529069516604352800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3141804538933841700529069516604352800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3141804538933841700529069516604352799999999 rfl
  have hInt41 : (4 : Int) * 3141804538933841700529069516604352800000000 < (4675186361500164457674946667754679842134441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1458340928765126570908561936846628326403322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G027082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G027082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G027082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4675186361500164457674946667754679842134441 : Int) - (Nat.log2 98181391841682553141533422393886025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G027082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G027082F04LogDown_exact : rdn (q11EdgeS001G027082F04LogArgument / pow2z q11EdgeS001G027082F04LogK) = q11EdgeS001G027082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G027082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G027082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F04LogArgument = N3.frac (4675186361500164457674946667754679842134441) (98181391841682553141533422393886025000000) := rfl
  have hInt10 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6283609077867683401058139033208705600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4675186361500164457674946667754679842134441 : Int) * 1 * (6283609077867683401058139033208705600000000 : Int) = (4675186361500164457674946667754679842134441 : Int) * 98181391841682553141533422393886025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F04LogArgument / pow2z q11EdgeS001G027082F04LogK) = N3.frac (4675186361500164457674946667754679842134441) (6283609077867683401058139033208705600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6283609077867683401058139033208705600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818068358930 : Int) * 6283609077867683401058139033208705600000000 ≤ (4675186361500164457674946667754679842134441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 334256565448042540112521885472926141833216 rfl
  have hInt18 : (4675186361500164457674946667754679842134441 : Int) * 1099511627776 < ((818068358930 : Int)+1) * 6283609077867683401058139033208705600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5949352512419640860945617147735779458166783 rfl
  have hBridge19 : (rdn (q11EdgeS001G027082F04LogArgument / pow2z q11EdgeS001G027082F04LogK)) = N3.frac (818068358930) 1099511627776 := root129_rdn_cert (818068358930 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082F04LogDown = N3.frac (409034179465) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818068358930 : Int) * 549755813888 = (409034179465 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G027082F04LogArgument / pow2z q11EdgeS001G027082F04LogK)) = q11EdgeS001G027082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082F04LogUp_exact : rup (q11EdgeS001G027082F04LogArgument / pow2z q11EdgeS001G027082F04LogK) = q11EdgeS001G027082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G027082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G027082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F04LogArgument = N3.frac (4675186361500164457674946667754679842134441) (98181391841682553141533422393886025000000) := rfl
  have hInt10 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6283609077867683401058139033208705600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4675186361500164457674946667754679842134441 : Int) * 1 * (6283609077867683401058139033208705600000000 : Int) = (4675186361500164457674946667754679842134441 : Int) * 98181391841682553141533422393886025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F04LogArgument / pow2z q11EdgeS001G027082F04LogK) = N3.frac (4675186361500164457674946667754679842134441) (6283609077867683401058139033208705600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6283609077867683401058139033208705600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818068358931 : Int)-1) * 6283609077867683401058139033208705600000000 < (4675186361500164457674946667754679842134441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 334256565448042540112521885472926141833215 rfl
  have hInt18 : (4675186361500164457674946667754679842134441 : Int) * 1099511627776 ≤ (818068358931 : Int) * 6283609077867683401058139033208705600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5949352512419640860945617147735779458166784 rfl
  have hBridge19 : (rup (q11EdgeS001G027082F04LogArgument / pow2z q11EdgeS001G027082F04LogK)) = N3.frac (818068358931) 1099511627776 := root129_rup_cert (818068358931 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082F04LogUp = N3.frac (818068358931) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818068358931 : Int) * 1099511627776 = (818068358931 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G027082F04LogArgument / pow2z q11EdgeS001G027082F04LogK)) = q11EdgeS001G027082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082F04LogY_exact : logCoordinate q11EdgeS001G027082F04LogDown = q11EdgeS001G027082F04LogY := by
  have hBridge1 : q11EdgeS001G027082F04LogDown = N3.frac (409034179465) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((409034179465 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140721634423 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G027082F04LogDown - (1 : Rat)) = N3.frac (-140721634423) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((409034179465 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (958789993353 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G027082F04LogDown + (1 : Rat)) = N3.frac (958789993353) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140721634423 : Int) * 549755813888 * (958789993353 : Int) = (-140721634423 : Int) * 549755813888 * (958789993353 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G027082F04LogDown - (1 : Rat)) / (q11EdgeS001G027082F04LogDown + (1 : Rat))) = N3.frac (-140721634423) (958789993353) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G027082F04LogDown = ((q11EdgeS001G027082F04LogDown - (1 : Rat)) / (q11EdgeS001G027082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G027082F04LogDown = N3.frac (-140721634423) (958789993353) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G027082F04LogY = N3.frac (-140721634423) (958789993353) := rfl
  have hInt23 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140721634423 : Int) * 958789993353 = (-140721634423 : Int) * 958789993353 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G027082F04LogDown = q11EdgeS001G027082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G027082F04LogH0 : Rat := ((84863774734149678353692773846933948591001375038928825522797784069262842561286627290839373134395223463414133397771269727556 : Rat) / 84250871592604434061309975462686827867340445783486439458297869051679643450949481003222372284846376190946337526268467012955)
def q11EdgeS001G027082F04LogH1 : Rat := ((30950673661258560352329612221983374659408953844901130107162416939472307309062178370353213852172569 : Rat) / 91648933789661521335184055388698191070910568571847460965155408513758407457604801461256201874613995)
def q11EdgeS001G027082F04LogH2 : Rat := ((20251355995765068403902194364413785923464000853244424599631790132201695776 : Rat) / 99696619227842792643370225732098035486609344018425674651423488881317874555)
def q11EdgeS001G027082F04LogH3 : Rat := ((3151429515666815135712663014025825103969438550237 : Rat) / 21690194254246068020712071862276436643072623203279)
def q11EdgeS001G027082F04LogH4 : Rat := ((381121628534978805662780 : Rat) / 3370686921630767875336233)
def q11EdgeS001G027082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082F04LogP1 : Rat := ((19802578394680458542929 : Rat) / 919278251353845784182609)
def q11EdgeS001G027082F04LogP2 : Rat := ((392142111077465286516900097580697057735899041 : Rat) / 845072503412184468339431371257523505574258046881)
def q11EdgeS001G027082F04LogP3 : Rat := ((7765424896466998592589459487317870576913903945375047403134708431089 : Rat) / 776856773203969812805482278431932744051501381961758503777325887386892529)
def q11EdgeS001G027082F04LogP4 : Rat := ((153775435280291122973914953497946498196307583033905105636192154213344018257192072544719681 : Rat) / 714147536023336529884551080950894995357744690170239955572639546860455123046271180217580793828161)
def q11EdgeS001G027082F04LogP5 : Rat := ((3045150112314076134462344921981713375082137980321827598876711126843539461252887009754053445415841933326009685649 : Rat) / 656500298124190395282934873735222035329925551559634593181541836766334884033372579245888615206595139150231201503390652049)
def q11EdgeS001G027082F04LogP6 : Rat := ((60301823822669495810800387305483712852930662410839122841892780112637253484376417030240139159564924832320083995712414185140459861725921 : Rat) / 603506446072884190172565763598541025844756272861259577121838005608480866860158535397920834433744502331090618281129314227668099706882274996015841)
theorem q11EdgeS001G027082F04LogH6_exact : hsum (q11EdgeS001G027082F04LogY ^ 2) 6 0 = q11EdgeS001G027082F04LogH6 := by
  have hBridge1 : q11EdgeS001G027082F04LogY = N3.frac (-140721634423) (958789993353) := rfl
  have hInt2 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140721634423 : Int) * (-140721634423 : Int) * (919278251353845784182609 : Int) = (19802578394680458542929 : Int) * 958789993353 * 958789993353 := rfl
  have hBridge6 : (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) = N3.frac (19802578394680458542929) (919278251353845784182609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F04LogY ^ 2) = (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) := pow_two q11EdgeS001G027082F04LogY
  have hBridge8 : (q11EdgeS001G027082F04LogY ^ 2) = N3.frac (19802578394680458542929) (919278251353845784182609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G027082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G027082F04LogH5_exact : hsum (q11EdgeS001G027082F04LogY ^ 2) 5 1 = q11EdgeS001G027082F04LogH5 := by
  have hBridge1 : q11EdgeS001G027082F04LogY = N3.frac (-140721634423) (958789993353) := rfl
  have hInt2 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140721634423 : Int) * (-140721634423 : Int) * (919278251353845784182609 : Int) = (19802578394680458542929 : Int) * 958789993353 * 958789993353 := rfl
  have hBridge6 : (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) = N3.frac (19802578394680458542929) (919278251353845784182609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F04LogY ^ 2) = (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) := pow_two q11EdgeS001G027082F04LogY
  have hBridge8 : (q11EdgeS001G027082F04LogY ^ 2) = N3.frac (19802578394680458542929) (919278251353845784182609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19802578394680458542929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 919278251353845784182609 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G027082F04LogY ^ 2) * q11EdgeS001G027082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082F04LogY ^ 2) * q11EdgeS001G027082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082F04LogY ^ 2) * q11EdgeS001G027082F04LogH6)) = q11EdgeS001G027082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F04LogY ^ 2) 5 0 q11EdgeS001G027082F04LogH6 q11EdgeS001G027082F04LogH5 q11EdgeS001G027082F04LogH6_exact hBridge32
theorem q11EdgeS001G027082F04LogH4_exact : hsum (q11EdgeS001G027082F04LogY ^ 2) 4 2 = q11EdgeS001G027082F04LogH4 := by
  have hBridge1 : q11EdgeS001G027082F04LogY = N3.frac (-140721634423) (958789993353) := rfl
  have hInt2 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140721634423 : Int) * (-140721634423 : Int) * (919278251353845784182609 : Int) = (19802578394680458542929 : Int) * 958789993353 * 958789993353 := rfl
  have hBridge6 : (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) = N3.frac (19802578394680458542929) (919278251353845784182609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F04LogY ^ 2) = (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) := pow_two q11EdgeS001G027082F04LogY
  have hBridge8 : (q11EdgeS001G027082F04LogY ^ 2) = N3.frac (19802578394680458542929) (919278251353845784182609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F04LogH4 = N3.frac (381121628534978805662780) (3370686921630767875336233) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10112060764892303626008699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19802578394680458542929 : Int) * (1 : Int) * (10112060764892303626008699 : Int) = (19802578394680458542929 : Int) * 919278251353845784182609 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G027082F04LogY ^ 2) * q11EdgeS001G027082F04LogH5) = N3.frac (19802578394680458542929) (10112060764892303626008699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10112060764892303626008699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3370686921630767875336233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10112060764892303626008699 + (19802578394680458542929 : Int) * 9) * (3370686921630767875336233 : Int) = (381121628534978805662780 : Int) * 9 * 10112060764892303626008699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082F04LogY ^ 2) * q11EdgeS001G027082F04LogH5)) = N3.frac (381121628534978805662780) (3370686921630767875336233) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3370686921630767875336233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3370686921630767875336233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (381121628534978805662780 : Int) * 3370686921630767875336233 = (381121628534978805662780 : Int) * 3370686921630767875336233 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082F04LogY ^ 2) * q11EdgeS001G027082F04LogH5)) = q11EdgeS001G027082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F04LogY ^ 2) 4 1 q11EdgeS001G027082F04LogH5 q11EdgeS001G027082F04LogH4 q11EdgeS001G027082F04LogH5_exact hBridge32
theorem q11EdgeS001G027082F04LogH3_exact : hsum (q11EdgeS001G027082F04LogY ^ 2) 3 3 = q11EdgeS001G027082F04LogH3 := by
  have hBridge1 : q11EdgeS001G027082F04LogY = N3.frac (-140721634423) (958789993353) := rfl
  have hInt2 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140721634423 : Int) * (-140721634423 : Int) * (919278251353845784182609 : Int) = (19802578394680458542929 : Int) * 958789993353 * 958789993353 := rfl
  have hBridge6 : (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) = N3.frac (19802578394680458542929) (919278251353845784182609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F04LogY ^ 2) = (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) := pow_two q11EdgeS001G027082F04LogY
  have hBridge8 : (q11EdgeS001G027082F04LogY ^ 2) = N3.frac (19802578394680458542929) (919278251353845784182609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F04LogH3 = N3.frac (3151429515666815135712663014025825103969438550237) (21690194254246068020712071862276436643072623203279) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F04LogH4 = N3.frac (381121628534978805662780) (3370686921630767875336233) := rfl
  have hInt19 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3370686921630767875336233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3098599179178009717244581694610919520438946171897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19802578394680458542929 : Int) * (381121628534978805662780 : Int) * (3098599179178009717244581694610919520438946171897 : Int) = (7547190926972202638297331344986511932927482620 : Int) * 919278251353845784182609 * 3370686921630767875336233 := rfl
  have hBridge23 : ((q11EdgeS001G027082F04LogY ^ 2) * q11EdgeS001G027082F04LogH4) = N3.frac (7547190926972202638297331344986511932927482620) (3098599179178009717244581694610919520438946171897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3098599179178009717244581694610919520438946171897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21690194254246068020712071862276436643072623203279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3098599179178009717244581694610919520438946171897 + (7547190926972202638297331344986511932927482620 : Int) * 7) * (21690194254246068020712071862276436643072623203279 : Int) = (3151429515666815135712663014025825103969438550237 : Int) * 7 * 3098599179178009717244581694610919520438946171897 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082F04LogY ^ 2) * q11EdgeS001G027082F04LogH4)) = N3.frac (3151429515666815135712663014025825103969438550237) (21690194254246068020712071862276436643072623203279) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21690194254246068020712071862276436643072623203279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21690194254246068020712071862276436643072623203279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3151429515666815135712663014025825103969438550237 : Int) * 21690194254246068020712071862276436643072623203279 = (3151429515666815135712663014025825103969438550237 : Int) * 21690194254246068020712071862276436643072623203279 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082F04LogY ^ 2) * q11EdgeS001G027082F04LogH4)) = q11EdgeS001G027082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F04LogY ^ 2) 3 2 q11EdgeS001G027082F04LogH4 q11EdgeS001G027082F04LogH3 q11EdgeS001G027082F04LogH4_exact hBridge32
theorem q11EdgeS001G027082F04LogH2_exact : hsum (q11EdgeS001G027082F04LogY ^ 2) 2 4 = q11EdgeS001G027082F04LogH2 := by
  have hBridge1 : q11EdgeS001G027082F04LogY = N3.frac (-140721634423) (958789993353) := rfl
  have hInt2 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140721634423 : Int) * (-140721634423 : Int) * (919278251353845784182609 : Int) = (19802578394680458542929 : Int) * 958789993353 * 958789993353 := rfl
  have hBridge6 : (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) = N3.frac (19802578394680458542929) (919278251353845784182609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F04LogY ^ 2) = (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) := pow_two q11EdgeS001G027082F04LogY
  have hBridge8 : (q11EdgeS001G027082F04LogY ^ 2) = N3.frac (19802578394680458542929) (919278251353845784182609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F04LogH2 = N3.frac (20251355995765068403902194364413785923464000853244424599631790132201695776) (99696619227842792643370225732098035486609344018425674651423488881317874555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F04LogH3 = N3.frac (3151429515666815135712663014025825103969438550237) (21690194254246068020712071862276436643072623203279) := rfl
  have hInt19 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21690194254246068020712071862276436643072623203279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19939323845568558528674045146419607097321868803685134930284697776263574911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19802578394680458542929 : Int) * (3151429515666815135712663014025825103969438550237 : Int) * (19939323845568558528674045146419607097321868803685134930284697776263574911 : Int) = (62406430039301975045629843598835765228426409911857933869418471187624173 : Int) * 919278251353845784182609 * 21690194254246068020712071862276436643072623203279 := rfl
  have hBridge23 : ((q11EdgeS001G027082F04LogY ^ 2) * q11EdgeS001G027082F04LogH3) = N3.frac (62406430039301975045629843598835765228426409911857933869418471187624173) (19939323845568558528674045146419607097321868803685134930284697776263574911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19939323845568558528674045146419607097321868803685134930284697776263574911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99696619227842792643370225732098035486609344018425674651423488881317874555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19939323845568558528674045146419607097321868803685134930284697776263574911 + (62406430039301975045629843598835765228426409911857933869418471187624173 : Int) * 5) * (99696619227842792643370225732098035486609344018425674651423488881317874555 : Int) = (20251355995765068403902194364413785923464000853244424599631790132201695776 : Int) * 5 * 19939323845568558528674045146419607097321868803685134930284697776263574911 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082F04LogY ^ 2) * q11EdgeS001G027082F04LogH3)) = N3.frac (20251355995765068403902194364413785923464000853244424599631790132201695776) (99696619227842792643370225732098035486609344018425674651423488881317874555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99696619227842792643370225732098035486609344018425674651423488881317874555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99696619227842792643370225732098035486609344018425674651423488881317874555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20251355995765068403902194364413785923464000853244424599631790132201695776 : Int) * 99696619227842792643370225732098035486609344018425674651423488881317874555 = (20251355995765068403902194364413785923464000853244424599631790132201695776 : Int) * 99696619227842792643370225732098035486609344018425674651423488881317874555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082F04LogY ^ 2) * q11EdgeS001G027082F04LogH3)) = q11EdgeS001G027082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F04LogY ^ 2) 2 3 q11EdgeS001G027082F04LogH3 q11EdgeS001G027082F04LogH2 q11EdgeS001G027082F04LogH3_exact hBridge32
theorem q11EdgeS001G027082F04LogH1_exact : hsum (q11EdgeS001G027082F04LogY ^ 2) 1 5 = q11EdgeS001G027082F04LogH1 := by
  have hBridge1 : q11EdgeS001G027082F04LogY = N3.frac (-140721634423) (958789993353) := rfl
  have hInt2 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140721634423 : Int) * (-140721634423 : Int) * (919278251353845784182609 : Int) = (19802578394680458542929 : Int) * 958789993353 * 958789993353 := rfl
  have hBridge6 : (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) = N3.frac (19802578394680458542929) (919278251353845784182609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F04LogY ^ 2) = (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) := pow_two q11EdgeS001G027082F04LogY
  have hBridge8 : (q11EdgeS001G027082F04LogY ^ 2) = N3.frac (19802578394680458542929) (919278251353845784182609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F04LogH1 = N3.frac (30950673661258560352329612221983374659408953844901130107162416939472307309062178370353213852172569) (91648933789661521335184055388698191070910568571847460965155408513758407457604801461256201874613995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F04LogH2 = N3.frac (20251355995765068403902194364413785923464000853244424599631790132201695776) (99696619227842792643370225732098035486609344018425674651423488881317874555) := rfl
  have hInt19 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99696619227842792643370225732098035486609344018425674651423488881317874555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91648933789661521335184055388698191070910568571847460965155408513758407457604801461256201874613995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19802578394680458542929 : Int) * (20251355995765068403902194364413785923464000853244424599631790132201695776 : Int) * (91648933789661521335184055388698191070910568571847460965155408513758407457604801461256201874613995 : Int) = (401029064704719907268260425750644302438764320951976452110614101552838156527244549934479893967904 : Int) * 919278251353845784182609 * 99696619227842792643370225732098035486609344018425674651423488881317874555 := rfl
  have hBridge23 : ((q11EdgeS001G027082F04LogY ^ 2) * q11EdgeS001G027082F04LogH2) = N3.frac (401029064704719907268260425750644302438764320951976452110614101552838156527244549934479893967904) (91648933789661521335184055388698191070910568571847460965155408513758407457604801461256201874613995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91648933789661521335184055388698191070910568571847460965155408513758407457604801461256201874613995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91648933789661521335184055388698191070910568571847460965155408513758407457604801461256201874613995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 91648933789661521335184055388698191070910568571847460965155408513758407457604801461256201874613995 + (401029064704719907268260425750644302438764320951976452110614101552838156527244549934479893967904 : Int) * 3) * (91648933789661521335184055388698191070910568571847460965155408513758407457604801461256201874613995 : Int) = (30950673661258560352329612221983374659408953844901130107162416939472307309062178370353213852172569 : Int) * 3 * 91648933789661521335184055388698191070910568571847460965155408513758407457604801461256201874613995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082F04LogY ^ 2) * q11EdgeS001G027082F04LogH2)) = N3.frac (30950673661258560352329612221983374659408953844901130107162416939472307309062178370353213852172569) (91648933789661521335184055388698191070910568571847460965155408513758407457604801461256201874613995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91648933789661521335184055388698191070910568571847460965155408513758407457604801461256201874613995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91648933789661521335184055388698191070910568571847460965155408513758407457604801461256201874613995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30950673661258560352329612221983374659408953844901130107162416939472307309062178370353213852172569 : Int) * 91648933789661521335184055388698191070910568571847460965155408513758407457604801461256201874613995 = (30950673661258560352329612221983374659408953844901130107162416939472307309062178370353213852172569 : Int) * 91648933789661521335184055388698191070910568571847460965155408513758407457604801461256201874613995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082F04LogY ^ 2) * q11EdgeS001G027082F04LogH2)) = q11EdgeS001G027082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F04LogY ^ 2) 1 4 q11EdgeS001G027082F04LogH2 q11EdgeS001G027082F04LogH1 q11EdgeS001G027082F04LogH2_exact hBridge32
theorem q11EdgeS001G027082F04LogH0_exact : hsum (q11EdgeS001G027082F04LogY ^ 2) 0 6 = q11EdgeS001G027082F04LogH0 := by
  have hBridge1 : q11EdgeS001G027082F04LogY = N3.frac (-140721634423) (958789993353) := rfl
  have hInt2 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140721634423 : Int) * (-140721634423 : Int) * (919278251353845784182609 : Int) = (19802578394680458542929 : Int) * 958789993353 * 958789993353 := rfl
  have hBridge6 : (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) = N3.frac (19802578394680458542929) (919278251353845784182609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F04LogY ^ 2) = (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) := pow_two q11EdgeS001G027082F04LogY
  have hBridge8 : (q11EdgeS001G027082F04LogY ^ 2) = N3.frac (19802578394680458542929) (919278251353845784182609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F04LogH0 = N3.frac (84863774734149678353692773846933948591001375038928825522797784069262842561286627290839373134395223463414133397771269727556) (84250871592604434061309975462686827867340445783486439458297869051679643450949481003222372284846376190946337526268467012955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F04LogH1 = N3.frac (30950673661258560352329612221983374659408953844901130107162416939472307309062178370353213852172569) (91648933789661521335184055388698191070910568571847460965155408513758407457604801461256201874613995) := rfl
  have hInt19 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91648933789661521335184055388698191070910568571847460965155408513758407457604801461256201874613995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84250871592604434061309975462686827867340445783486439458297869051679643450949481003222372284846376190946337526268467012955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19802578394680458542929 : Int) * (30950673661258560352329612221983374659408953844901130107162416939472307309062178370353213852172569 : Int) * (84250871592604434061309975462686827867340445783486439458297869051679643450949481003222372284846376190946337526268467012955 : Int) = (612903141545244292382798384247120723660929255442386064499915017583199110337146287617000849548847272467795871502802714601 : Int) * 919278251353845784182609 * 91648933789661521335184055388698191070910568571847460965155408513758407457604801461256201874613995 := rfl
  have hBridge23 : ((q11EdgeS001G027082F04LogY ^ 2) * q11EdgeS001G027082F04LogH1) = N3.frac (612903141545244292382798384247120723660929255442386064499915017583199110337146287617000849548847272467795871502802714601) (84250871592604434061309975462686827867340445783486439458297869051679643450949481003222372284846376190946337526268467012955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84250871592604434061309975462686827867340445783486439458297869051679643450949481003222372284846376190946337526268467012955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84250871592604434061309975462686827867340445783486439458297869051679643450949481003222372284846376190946337526268467012955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84250871592604434061309975462686827867340445783486439458297869051679643450949481003222372284846376190946337526268467012955 + (612903141545244292382798384247120723660929255442386064499915017583199110337146287617000849548847272467795871502802714601 : Int) * 1) * (84250871592604434061309975462686827867340445783486439458297869051679643450949481003222372284846376190946337526268467012955 : Int) = (84863774734149678353692773846933948591001375038928825522797784069262842561286627290839373134395223463414133397771269727556 : Int) * 1 * 84250871592604434061309975462686827867340445783486439458297869051679643450949481003222372284846376190946337526268467012955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082F04LogY ^ 2) * q11EdgeS001G027082F04LogH1)) = N3.frac (84863774734149678353692773846933948591001375038928825522797784069262842561286627290839373134395223463414133397771269727556) (84250871592604434061309975462686827867340445783486439458297869051679643450949481003222372284846376190946337526268467012955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84250871592604434061309975462686827867340445783486439458297869051679643450949481003222372284846376190946337526268467012955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84250871592604434061309975462686827867340445783486439458297869051679643450949481003222372284846376190946337526268467012955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84863774734149678353692773846933948591001375038928825522797784069262842561286627290839373134395223463414133397771269727556 : Int) * 84250871592604434061309975462686827867340445783486439458297869051679643450949481003222372284846376190946337526268467012955 = (84863774734149678353692773846933948591001375038928825522797784069262842561286627290839373134395223463414133397771269727556 : Int) * 84250871592604434061309975462686827867340445783486439458297869051679643450949481003222372284846376190946337526268467012955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082F04LogY ^ 2) * q11EdgeS001G027082F04LogH1)) = q11EdgeS001G027082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F04LogY ^ 2) 0 5 q11EdgeS001G027082F04LogH1 q11EdgeS001G027082F04LogH0 q11EdgeS001G027082F04LogH1_exact hBridge32
theorem q11EdgeS001G027082F04LogP0_exact : (q11EdgeS001G027082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G027082F04LogP0 := by
  have hBridge1 : q11EdgeS001G027082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G027082F04LogP1_exact : (q11EdgeS001G027082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G027082F04LogP1 := by
  have hBridge1 : q11EdgeS001G027082F04LogP1 = N3.frac (19802578394680458542929) (919278251353845784182609) := rfl
  have hBridge2 : q11EdgeS001G027082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082F04LogY = N3.frac (-140721634423) (958789993353) := rfl
  have hInt4 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140721634423 : Int) * (-140721634423 : Int) * (919278251353845784182609 : Int) = (19802578394680458542929 : Int) * 958789993353 * 958789993353 := rfl
  have hBridge8 : (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) = N3.frac (19802578394680458542929) (919278251353845784182609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F04LogY ^ 2) = (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) := pow_two q11EdgeS001G027082F04LogY
  have hBridge10 : (q11EdgeS001G027082F04LogY ^ 2) = N3.frac (19802578394680458542929) (919278251353845784182609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19802578394680458542929 : Int) * (919278251353845784182609 : Int) = (19802578394680458542929 : Int) * 1 * 919278251353845784182609 := rfl
  have hBridge15 : (q11EdgeS001G027082F04LogP0 * (q11EdgeS001G027082F04LogY ^ 2)) = N3.frac (19802578394680458542929) (919278251353845784182609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19802578394680458542929 : Int) * 919278251353845784182609 = (19802578394680458542929 : Int) * 919278251353845784182609 := rfl
  have hBridge19 : (q11EdgeS001G027082F04LogP0 * (q11EdgeS001G027082F04LogY ^ 2)) = q11EdgeS001G027082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F04LogY ^ 2) 0 q11EdgeS001G027082F04LogP0 q11EdgeS001G027082F04LogP1 q11EdgeS001G027082F04LogP0_exact hBridge19
theorem q11EdgeS001G027082F04LogP2_exact : (q11EdgeS001G027082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G027082F04LogP2 := by
  have hBridge1 : q11EdgeS001G027082F04LogP2 = N3.frac (392142111077465286516900097580697057735899041) (845072503412184468339431371257523505574258046881) := rfl
  have hBridge2 : q11EdgeS001G027082F04LogP1 = N3.frac (19802578394680458542929) (919278251353845784182609) := rfl
  have hBridge3 : q11EdgeS001G027082F04LogY = N3.frac (-140721634423) (958789993353) := rfl
  have hInt4 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140721634423 : Int) * (-140721634423 : Int) * (919278251353845784182609 : Int) = (19802578394680458542929 : Int) * 958789993353 * 958789993353 := rfl
  have hBridge8 : (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) = N3.frac (19802578394680458542929) (919278251353845784182609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F04LogY ^ 2) = (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) := pow_two q11EdgeS001G027082F04LogY
  have hBridge10 : (q11EdgeS001G027082F04LogY ^ 2) = N3.frac (19802578394680458542929) (919278251353845784182609) := hBridge9.trans hBridge8
  have hInt11 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (845072503412184468339431371257523505574258046881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19802578394680458542929 : Int) * (19802578394680458542929 : Int) * (845072503412184468339431371257523505574258046881 : Int) = (392142111077465286516900097580697057735899041 : Int) * 919278251353845784182609 * 919278251353845784182609 := rfl
  have hBridge15 : (q11EdgeS001G027082F04LogP1 * (q11EdgeS001G027082F04LogY ^ 2)) = N3.frac (392142111077465286516900097580697057735899041) (845072503412184468339431371257523505574258046881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (845072503412184468339431371257523505574258046881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (845072503412184468339431371257523505574258046881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (392142111077465286516900097580697057735899041 : Int) * 845072503412184468339431371257523505574258046881 = (392142111077465286516900097580697057735899041 : Int) * 845072503412184468339431371257523505574258046881 := rfl
  have hBridge19 : (q11EdgeS001G027082F04LogP1 * (q11EdgeS001G027082F04LogY ^ 2)) = q11EdgeS001G027082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F04LogY ^ 2) 1 q11EdgeS001G027082F04LogP1 q11EdgeS001G027082F04LogP2 q11EdgeS001G027082F04LogP1_exact hBridge19
theorem q11EdgeS001G027082F04LogP3_exact : (q11EdgeS001G027082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G027082F04LogP3 := by
  have hBridge1 : q11EdgeS001G027082F04LogP3 = N3.frac (7765424896466998592589459487317870576913903945375047403134708431089) (776856773203969812805482278431932744051501381961758503777325887386892529) := rfl
  have hBridge2 : q11EdgeS001G027082F04LogP2 = N3.frac (392142111077465286516900097580697057735899041) (845072503412184468339431371257523505574258046881) := rfl
  have hBridge3 : q11EdgeS001G027082F04LogY = N3.frac (-140721634423) (958789993353) := rfl
  have hInt4 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140721634423 : Int) * (-140721634423 : Int) * (919278251353845784182609 : Int) = (19802578394680458542929 : Int) * 958789993353 * 958789993353 := rfl
  have hBridge8 : (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) = N3.frac (19802578394680458542929) (919278251353845784182609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F04LogY ^ 2) = (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) := pow_two q11EdgeS001G027082F04LogY
  have hBridge10 : (q11EdgeS001G027082F04LogY ^ 2) = N3.frac (19802578394680458542929) (919278251353845784182609) := hBridge9.trans hBridge8
  have hInt11 : (845072503412184468339431371257523505574258046881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (776856773203969812805482278431932744051501381961758503777325887386892529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (392142111077465286516900097580697057735899041 : Int) * (19802578394680458542929 : Int) * (776856773203969812805482278431932744051501381961758503777325887386892529 : Int) = (7765424896466998592589459487317870576913903945375047403134708431089 : Int) * 845072503412184468339431371257523505574258046881 * 919278251353845784182609 := rfl
  have hBridge15 : (q11EdgeS001G027082F04LogP2 * (q11EdgeS001G027082F04LogY ^ 2)) = N3.frac (7765424896466998592589459487317870576913903945375047403134708431089) (776856773203969812805482278431932744051501381961758503777325887386892529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (776856773203969812805482278431932744051501381961758503777325887386892529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (776856773203969812805482278431932744051501381961758503777325887386892529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7765424896466998592589459487317870576913903945375047403134708431089 : Int) * 776856773203969812805482278431932744051501381961758503777325887386892529 = (7765424896466998592589459487317870576913903945375047403134708431089 : Int) * 776856773203969812805482278431932744051501381961758503777325887386892529 := rfl
  have hBridge19 : (q11EdgeS001G027082F04LogP2 * (q11EdgeS001G027082F04LogY ^ 2)) = q11EdgeS001G027082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F04LogY ^ 2) 2 q11EdgeS001G027082F04LogP2 q11EdgeS001G027082F04LogP3 q11EdgeS001G027082F04LogP2_exact hBridge19
theorem q11EdgeS001G027082F04LogP4_exact : (q11EdgeS001G027082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G027082F04LogP4 := by
  have hBridge1 : q11EdgeS001G027082F04LogP4 = N3.frac (153775435280291122973914953497946498196307583033905105636192154213344018257192072544719681) (714147536023336529884551080950894995357744690170239955572639546860455123046271180217580793828161) := rfl
  have hBridge2 : q11EdgeS001G027082F04LogP3 = N3.frac (7765424896466998592589459487317870576913903945375047403134708431089) (776856773203969812805482278431932744051501381961758503777325887386892529) := rfl
  have hBridge3 : q11EdgeS001G027082F04LogY = N3.frac (-140721634423) (958789993353) := rfl
  have hInt4 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140721634423 : Int) * (-140721634423 : Int) * (919278251353845784182609 : Int) = (19802578394680458542929 : Int) * 958789993353 * 958789993353 := rfl
  have hBridge8 : (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) = N3.frac (19802578394680458542929) (919278251353845784182609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F04LogY ^ 2) = (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) := pow_two q11EdgeS001G027082F04LogY
  have hBridge10 : (q11EdgeS001G027082F04LogY ^ 2) = N3.frac (19802578394680458542929) (919278251353845784182609) := hBridge9.trans hBridge8
  have hInt11 : (776856773203969812805482278431932744051501381961758503777325887386892529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (714147536023336529884551080950894995357744690170239955572639546860455123046271180217580793828161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7765424896466998592589459487317870576913903945375047403134708431089 : Int) * (19802578394680458542929 : Int) * (714147536023336529884551080950894995357744690170239955572639546860455123046271180217580793828161 : Int) = (153775435280291122973914953497946498196307583033905105636192154213344018257192072544719681 : Int) * 776856773203969812805482278431932744051501381961758503777325887386892529 * 919278251353845784182609 := rfl
  have hBridge15 : (q11EdgeS001G027082F04LogP3 * (q11EdgeS001G027082F04LogY ^ 2)) = N3.frac (153775435280291122973914953497946498196307583033905105636192154213344018257192072544719681) (714147536023336529884551080950894995357744690170239955572639546860455123046271180217580793828161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (714147536023336529884551080950894995357744690170239955572639546860455123046271180217580793828161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (714147536023336529884551080950894995357744690170239955572639546860455123046271180217580793828161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (153775435280291122973914953497946498196307583033905105636192154213344018257192072544719681 : Int) * 714147536023336529884551080950894995357744690170239955572639546860455123046271180217580793828161 = (153775435280291122973914953497946498196307583033905105636192154213344018257192072544719681 : Int) * 714147536023336529884551080950894995357744690170239955572639546860455123046271180217580793828161 := rfl
  have hBridge19 : (q11EdgeS001G027082F04LogP3 * (q11EdgeS001G027082F04LogY ^ 2)) = q11EdgeS001G027082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F04LogY ^ 2) 3 q11EdgeS001G027082F04LogP3 q11EdgeS001G027082F04LogP4 q11EdgeS001G027082F04LogP3_exact hBridge19
theorem q11EdgeS001G027082F04LogP5_exact : (q11EdgeS001G027082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G027082F04LogP5 := by
  have hBridge1 : q11EdgeS001G027082F04LogP5 = N3.frac (3045150112314076134462344921981713375082137980321827598876711126843539461252887009754053445415841933326009685649) (656500298124190395282934873735222035329925551559634593181541836766334884033372579245888615206595139150231201503390652049) := rfl
  have hBridge2 : q11EdgeS001G027082F04LogP4 = N3.frac (153775435280291122973914953497946498196307583033905105636192154213344018257192072544719681) (714147536023336529884551080950894995357744690170239955572639546860455123046271180217580793828161) := rfl
  have hBridge3 : q11EdgeS001G027082F04LogY = N3.frac (-140721634423) (958789993353) := rfl
  have hInt4 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140721634423 : Int) * (-140721634423 : Int) * (919278251353845784182609 : Int) = (19802578394680458542929 : Int) * 958789993353 * 958789993353 := rfl
  have hBridge8 : (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) = N3.frac (19802578394680458542929) (919278251353845784182609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F04LogY ^ 2) = (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) := pow_two q11EdgeS001G027082F04LogY
  have hBridge10 : (q11EdgeS001G027082F04LogY ^ 2) = N3.frac (19802578394680458542929) (919278251353845784182609) := hBridge9.trans hBridge8
  have hInt11 : (714147536023336529884551080950894995357744690170239955572639546860455123046271180217580793828161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (656500298124190395282934873735222035329925551559634593181541836766334884033372579245888615206595139150231201503390652049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (153775435280291122973914953497946498196307583033905105636192154213344018257192072544719681 : Int) * (19802578394680458542929 : Int) * (656500298124190395282934873735222035329925551559634593181541836766334884033372579245888615206595139150231201503390652049 : Int) = (3045150112314076134462344921981713375082137980321827598876711126843539461252887009754053445415841933326009685649 : Int) * 714147536023336529884551080950894995357744690170239955572639546860455123046271180217580793828161 * 919278251353845784182609 := rfl
  have hBridge15 : (q11EdgeS001G027082F04LogP4 * (q11EdgeS001G027082F04LogY ^ 2)) = N3.frac (3045150112314076134462344921981713375082137980321827598876711126843539461252887009754053445415841933326009685649) (656500298124190395282934873735222035329925551559634593181541836766334884033372579245888615206595139150231201503390652049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (656500298124190395282934873735222035329925551559634593181541836766334884033372579245888615206595139150231201503390652049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (656500298124190395282934873735222035329925551559634593181541836766334884033372579245888615206595139150231201503390652049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3045150112314076134462344921981713375082137980321827598876711126843539461252887009754053445415841933326009685649 : Int) * 656500298124190395282934873735222035329925551559634593181541836766334884033372579245888615206595139150231201503390652049 = (3045150112314076134462344921981713375082137980321827598876711126843539461252887009754053445415841933326009685649 : Int) * 656500298124190395282934873735222035329925551559634593181541836766334884033372579245888615206595139150231201503390652049 := rfl
  have hBridge19 : (q11EdgeS001G027082F04LogP4 * (q11EdgeS001G027082F04LogY ^ 2)) = q11EdgeS001G027082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F04LogY ^ 2) 4 q11EdgeS001G027082F04LogP4 q11EdgeS001G027082F04LogP5 q11EdgeS001G027082F04LogP4_exact hBridge19
theorem q11EdgeS001G027082F04LogP6_exact : (q11EdgeS001G027082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G027082F04LogP6 := by
  have hBridge1 : q11EdgeS001G027082F04LogP6 = N3.frac (60301823822669495810800387305483712852930662410839122841892780112637253484376417030240139159564924832320083995712414185140459861725921) (603506446072884190172565763598541025844756272861259577121838005608480866860158535397920834433744502331090618281129314227668099706882274996015841) := rfl
  have hBridge2 : q11EdgeS001G027082F04LogP5 = N3.frac (3045150112314076134462344921981713375082137980321827598876711126843539461252887009754053445415841933326009685649) (656500298124190395282934873735222035329925551559634593181541836766334884033372579245888615206595139150231201503390652049) := rfl
  have hBridge3 : q11EdgeS001G027082F04LogY = N3.frac (-140721634423) (958789993353) := rfl
  have hInt4 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140721634423 : Int) * (-140721634423 : Int) * (919278251353845784182609 : Int) = (19802578394680458542929 : Int) * 958789993353 * 958789993353 := rfl
  have hBridge8 : (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) = N3.frac (19802578394680458542929) (919278251353845784182609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F04LogY ^ 2) = (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) := pow_two q11EdgeS001G027082F04LogY
  have hBridge10 : (q11EdgeS001G027082F04LogY ^ 2) = N3.frac (19802578394680458542929) (919278251353845784182609) := hBridge9.trans hBridge8
  have hInt11 : (656500298124190395282934873735222035329925551559634593181541836766334884033372579245888615206595139150231201503390652049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (603506446072884190172565763598541025844756272861259577121838005608480866860158535397920834433744502331090618281129314227668099706882274996015841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3045150112314076134462344921981713375082137980321827598876711126843539461252887009754053445415841933326009685649 : Int) * (19802578394680458542929 : Int) * (603506446072884190172565763598541025844756272861259577121838005608480866860158535397920834433744502331090618281129314227668099706882274996015841 : Int) = (60301823822669495810800387305483712852930662410839122841892780112637253484376417030240139159564924832320083995712414185140459861725921 : Int) * 656500298124190395282934873735222035329925551559634593181541836766334884033372579245888615206595139150231201503390652049 * 919278251353845784182609 := rfl
  have hBridge15 : (q11EdgeS001G027082F04LogP5 * (q11EdgeS001G027082F04LogY ^ 2)) = N3.frac (60301823822669495810800387305483712852930662410839122841892780112637253484376417030240139159564924832320083995712414185140459861725921) (603506446072884190172565763598541025844756272861259577121838005608480866860158535397920834433744502331090618281129314227668099706882274996015841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (603506446072884190172565763598541025844756272861259577121838005608480866860158535397920834433744502331090618281129314227668099706882274996015841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (603506446072884190172565763598541025844756272861259577121838005608480866860158535397920834433744502331090618281129314227668099706882274996015841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60301823822669495810800387305483712852930662410839122841892780112637253484376417030240139159564924832320083995712414185140459861725921 : Int) * 603506446072884190172565763598541025844756272861259577121838005608480866860158535397920834433744502331090618281129314227668099706882274996015841 = (60301823822669495810800387305483712852930662410839122841892780112637253484376417030240139159564924832320083995712414185140459861725921 : Int) * 603506446072884190172565763598541025844756272861259577121838005608480866860158535397920834433744502331090618281129314227668099706882274996015841 := rfl
  have hBridge19 : (q11EdgeS001G027082F04LogP5 * (q11EdgeS001G027082F04LogY ^ 2)) = q11EdgeS001G027082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F04LogY ^ 2) 5 q11EdgeS001G027082F04LogP5 q11EdgeS001G027082F04LogP6 q11EdgeS001G027082F04LogP5_exact hBridge19
def q11EdgeS001G027082F04LogPositive : QI := ⟨((4247641676015 : Rat) / 1099511627776), ((4247641676083 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G027082F04LogPositive_exact : logPos q11EdgeS001G027082F04LogArgument q11EdgeS001G027082F04LogK = q11EdgeS001G027082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G027082F04LogArgument q11EdgeS001G027082F04LogK q11EdgeS001G027082F04LogDown q11EdgeS001G027082F04LogUp q11EdgeS001G027082F04LogY q11EdgeS001G027082F04LogH0 q11EdgeS001G027082F04LogP6 q11EdgeS001G027082F04LogPositive
    q11EdgeS001G027082F04LogDown_exact q11EdgeS001G027082F04LogUp_exact q11EdgeS001G027082F04LogY_exact q11EdgeS001G027082F04LogH0_exact q11EdgeS001G027082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F04LogDown = N3.frac (409034179465) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G027082F04LogUp = N3.frac (818068358931) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G027082F04LogY = N3.frac (-140721634423) (958789993353) := rfl
  have hBridge7 : q11EdgeS001G027082F04LogH0 = N3.frac (84863774734149678353692773846933948591001375038928825522797784069262842561286627290839373134395223463414133397771269727556) (84250871592604434061309975462686827867340445783486439458297869051679643450949481003222372284846376190946337526268467012955) := rfl
  have hBridge8 : q11EdgeS001G027082F04LogP6 = N3.frac (60301823822669495810800387305483712852930662410839122841892780112637253484376417030240139159564924832320083995712414185140459861725921) (603506446072884190172565763598541025844756272861259577121838005608480866860158535397920834433744502331090618281129314227668099706882274996015841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (409034179465 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409034179464 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G027082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (958789993353 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 958789993352 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140721634423 : Int) * 1 < (0 : Int) * 958789993353 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140721634422 rfl
  have hBridge16 : q11EdgeS001G027082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G027082F04LogY) = N3.frac (140721634423) (958789993353) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140721634423) (958789993353))
  have hInt18 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (84250871592604434061309975462686827867340445783486439458297869051679643450949481003222372284846376190946337526268467012955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80778892614257661857601718168342096790448001178537020165387050788753989757821262872618378094568748450743576415590637950244624214888115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140721634423 : Int) * (84863774734149678353692773846933948591001375038928825522797784069262842561286627290839373134395223463414133397771269727556 : Int) * (80778892614257661857601718168342096790448001178537020165387050788753989757821262872618378094568748450743576415590637950244624214888115 : Int) = (-11942169083894835051051391013345054473050771445718459578735901621949299042007181738140153163032852283415955595452523461573662241260188 : Int) * 958789993353 * 84250871592604434061309975462686827867340445783486439458297869051679643450949481003222372284846376190946337526268467012955 := rfl
  have hBridge22 : (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogH0) = N3.frac (-11942169083894835051051391013345054473050771445718459578735901621949299042007181738140153163032852283415955595452523461573662241260188) (80778892614257661857601718168342096790448001178537020165387050788753989757821262872618378094568748450743576415590637950244624214888115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (80778892614257661857601718168342096790448001178537020165387050788753989757821262872618378094568748450743576415590637950244624214888115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80778892614257661857601718168342096790448001178537020165387050788753989757821262872618378094568748450743576415590637950244624214888115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11942169083894835051051391013345054473050771445718459578735901621949299042007181738140153163032852283415955595452523461573662241260188 : Int) * (80778892614257661857601718168342096790448001178537020165387050788753989757821262872618378094568748450743576415590637950244624214888115 : Int) = (-23884338167789670102102782026690108946101542891436919157471803243898598084014363476280306326065704566831911190905046923147324482520376 : Int) * 1 * 80778892614257661857601718168342096790448001178537020165387050788753989757821262872618378094568748450743576415590637950244624214888115 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogH0)) = N3.frac (-23884338167789670102102782026690108946101542891436919157471803243898598084014363476280306326065704566831911190905046923147324482520376) (80778892614257661857601718168342096790448001178537020165387050788753989757821262872618378094568748450743576415590637950244624214888115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (603506446072884190172565763598541025844756272861259577121838005608480866860158535397920834433744502331090618281129314227668099706882274996015841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (578635941418713285649093116403600519530191668066552124239854652268498147057279080134698732056750104908926666907004635473679345646651797691783546293872704873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140721634423 : Int) * (60301823822669495810800387305483712852930662410839122841892780112637253484376417030240139159564924832320083995712414185140459861725921 : Int) * (578635941418713285649093116403600519530191668066552124239854652268498147057279080134698732056750104908926666907004635473679345646651797691783546293872704873 : Int) = (8485771207013849169441182077429089063270815039945330877222824632373664347239201099452044198712941815987221434965295448404095231567900184784978583 : Int) * 958789993353 * 603506446072884190172565763598541025844756272861259577121838005608480866860158535397920834433744502331090618281129314227668099706882274996015841 := rfl
  have hBridge32 : ((-q11EdgeS001G027082F04LogY) * q11EdgeS001G027082F04LogP6) = N3.frac (8485771207013849169441182077429089063270815039945330877222824632373664347239201099452044198712941815987221434965295448404095231567900184784978583) (578635941418713285649093116403600519530191668066552124239854652268498147057279080134698732056750104908926666907004635473679345646651797691783546293872704873) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (958789993353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140721634423 : Int) * (-140721634423 : Int) * (919278251353845784182609 : Int) = (19802578394680458542929 : Int) * 958789993353 * 958789993353 := rfl
  have hBridge37 : (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) = N3.frac (19802578394680458542929) (919278251353845784182609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G027082F04LogY ^ 2) = (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogY) := pow_two q11EdgeS001G027082F04LogY
  have hBridge39 : (q11EdgeS001G027082F04LogY ^ 2) = N3.frac (19802578394680458542929) (919278251353845784182609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 919278251353845784182609 - (19802578394680458542929 : Int) * 1) * (919278251353845784182609 : Int) = (899475672959165325639680 : Int) * 1 * 919278251353845784182609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G027082F04LogY ^ 2)) = N3.frac (899475672959165325639680) (919278251353845784182609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (578635941418713285649093116403600519530191668066552124239854652268498147057279080134698732056750104908926666907004635473679345646651797691783546293872704873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (919278251353845784182609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (566171289312510857296225446659993092215928660505750373592711870236344496312303220191385878697954677064971239518684568731160775647553488906702258808249384960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (899475672959165325639680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8485771207013849169441182077429089063270815039945330877222824632373664347239201099452044198712941815987221434965295448404095231567900184784978583 : Int) * 919278251353845784182609 * (566171289312510857296225446659993092215928660505750373592711870236344496312303220191385878697954677064971239518684568731160775647553488906702258808249384960 : Int) = (8485771207013849169441182077429089063270815039945330877222824632373664347239201099452044198712941815987221434965295448404095231567900184784978583 : Int) * 578635941418713285649093116403600519530191668066552124239854652268498147057279080134698732056750104908926666907004635473679345646651797691783546293872704873 * (899475672959165325639680 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G027082F04LogY) * q11EdgeS001G027082F04LogP6) / ((1 : Rat) - (q11EdgeS001G027082F04LogY ^ 2))) = N3.frac (8485771207013849169441182077429089063270815039945330877222824632373664347239201099452044198712941815987221434965295448404095231567900184784978583) (566171289312510857296225446659993092215928660505750373592711870236344496312303220191385878697954677064971239518684568731160775647553488906702258808249384960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (566171289312510857296225446659993092215928660505750373592711870236344496312303220191385878697954677064971239518684568731160775647553488906702258808249384960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (283085644656255428648112723329996546107964330252875186796355935118172248156151610095692939348977338532485619759342284365580387823776744453351129404124692480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8485771207013849169441182077429089063270815039945330877222824632373664347239201099452044198712941815987221434965295448404095231567900184784978583 : Int) * (283085644656255428648112723329996546107964330252875186796355935118172248156151610095692939348977338532485619759342284365580387823776744453351129404124692480 : Int) = (8485771207013849169441182077429089063270815039945330877222824632373664347239201099452044198712941815987221434965295448404095231567900184784978583 : Int) * 1 * 566171289312510857296225446659993092215928660505750373592711870236344496312303220191385878697954677064971239518684568731160775647553488906702258808249384960 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G027082F04LogY) * q11EdgeS001G027082F04LogP6) / ((1 : Rat) - (q11EdgeS001G027082F04LogY ^ 2)))) = N3.frac (8485771207013849169441182077429089063270815039945330877222824632373664347239201099452044198712941815987221434965295448404095231567900184784978583) (283085644656255428648112723329996546107964330252875186796355935118172248156151610095692939348977338532485619759342284365580387823776744453351129404124692480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G027082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G027082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G027082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G027082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((818068358931 : Int) * 549755813888 - (409034179465 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G027082F04LogUp - q11EdgeS001G027082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818068358930 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (409034179465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (818068358930 : Int) = (1 : Int) * 1099511627776 * (409034179465 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G027082F04LogUp - q11EdgeS001G027082F04LogDown) / q11EdgeS001G027082F04LogDown) = N3.frac (1) (818068358930) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (80778892614257661857601718168342096790448001178537020165387050788753989757821262872618378094568748450743576415590637950244624214888115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (283085644656255428648112723329996546107964330252875186796355935118172248156151610095692939348977338532485619759342284365580387823776744453351129404124692480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4359518927706333601180935939281946810062650685894277876663881400819852621604734795473671265974251013400278544293871179229937972486161864581607392823520264192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-23884338167789670102102782026690108946101542891436919157471803243898598084014363476280306326065704566831911190905046923147324482520376 : Int) * 283085644656255428648112723329996546107964330252875186796355935118172248156151610095692939348977338532485619759342284365580387823776744453351129404124692480 - (8485771207013849169441182077429089063270815039945330877222824632373664347239201099452044198712941815987221434965295448404095231567900184784978583 : Int) * 80778892614257661857601718168342096790448001178537020165387050788753989757821262872618378094568748450743576415590637950244624214888115) * (4359518927706333601180935939281946810062650685894277876663881400819852621604734795473671265974251013400278544293871179229937972486161864581607392823520264192 : Int) = (-1289002868930094352556618799458864321412130873629454671568281572388851991032455325517556940758399794755296668306642905168230672147186749501065610254138717359 : Int) * 80778892614257661857601718168342096790448001178537020165387050788753989757821262872618378094568748450743576415590637950244624214888115 * 283085644656255428648112723329996546107964330252875186796355935118172248156151610095692939348977338532485619759342284365580387823776744453351129404124692480 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082F04LogY) * q11EdgeS001G027082F04LogP6) / ((1 : Rat) - (q11EdgeS001G027082F04LogY ^ 2))))) = N3.frac (-1289002868930094352556618799458864321412130873629454671568281572388851991032455325517556940758399794755296668306642905168230672147186749501065610254138717359) (4359518927706333601180935939281946810062650685894277876663881400819852621604734795473671265974251013400278544293871179229937972486161864581607392823520264192) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G027082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4359518927706333601180935939281946810062650685894277876663881400819852621604734795473671265974251013400278544293871179229937972486161864581607392823520264192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2078780616620222855177371949807141690284085600802554071742954922113348303606383702980838425624013430309428474566398229231804834597664768496326157008896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1289002868930094352556618799458864321412130873629454671568281572388851991032455325517556940758399794755296668306642905168230672147186749501065610254138717359 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 4359518927706333601180935939281946810062650685894277876663881400819852621604734795473671265974251013400278544293871179229937972486161864581607392823520264192) * (2078780616620222855177371949807141690284085600802554071742954922113348303606383702980838425624013430309428474566398229231804834597664768496326157008896000000000000000000000 : Int) = (8030761075541530952230925479663863145425182434111907321604258466051836115453100826907141751063575205404920369512384980384118087033698584561119977496088010958158010963894917 : Int) * 4359518927706333601180935939281946810062650685894277876663881400819852621604734795473671265974251013400278544293871179229937972486161864581607392823520264192 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082F04LogY) * q11EdgeS001G027082F04LogP6) / ((1 : Rat) - (q11EdgeS001G027082F04LogY ^ 2))))) + ((q11EdgeS001G027082F04LogK : Rat) * L2.lo)) = N3.frac (8030761075541530952230925479663863145425182434111907321604258466051836115453100826907141751063575205404920369512384980384118087033698584561119977496088010958158010963894917) (2078780616620222855177371949807141690284085600802554071742954922113348303606383702980838425624013430309428474566398229231804834597664768496326157008896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (80778892614257661857601718168342096790448001178537020165387050788753989757821262872618378094568748450743576415590637950244624214888115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (283085644656255428648112723329996546107964330252875186796355935118172248156151610095692939348977338532485619759342284365580387823776744453351129404124692480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (21797594638531668005904679696409734050313253429471389383319407004099263108023673977368356329871255067001392721469355896149689862430809322908036964117601320960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-23884338167789670102102782026690108946101542891436919157471803243898598084014363476280306326065704566831911190905046923147324482520376 : Int) * 283085644656255428648112723329996546107964330252875186796355935118172248156151610095692939348977338532485619759342284365580387823776744453351129404124692480 + (8485771207013849169441182077429089063270815039945330877222824632373664347239201099452044198712941815987221434965295448404095231567900184784978583 : Int) * 80778892614257661857601718168342096790448001178537020165387050788753989757821262872618378094568748450743576415590637950244624214888115) * (21797594638531668005904679696409734050313253429471389383319407004099263108023673977368356329871255067001392721469355896149689862430809322908036964117601320960 : Int) = (-6445014343343662996902961225200379567136574652403567841689826906851944961776732318112947734476384167174690301871182424856497861681703081843871422813806885013 : Int) * 80778892614257661857601718168342096790448001178537020165387050788753989757821262872618378094568748450743576415590637950244624214888115 * 283085644656255428648112723329996546107964330252875186796355935118172248156151610095692939348977338532485619759342284365580387823776744453351129404124692480 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082F04LogY) * q11EdgeS001G027082F04LogP6) / ((1 : Rat) - (q11EdgeS001G027082F04LogY ^ 2))))) = N3.frac (-6445014343343662996902961225200379567136574652403567841689826906851944961776732318112947734476384167174690301871182424856497861681703081843871422813806885013) (21797594638531668005904679696409734050313253429471389383319407004099263108023673977368356329871255067001392721469355896149689862430809322908036964117601320960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (21797594638531668005904679696409734050313253429471389383319407004099263108023673977368356329871255067001392721469355896149689862430809322908036964117601320960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818068358930 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21797594638531668005904679696409734050313253429471389383319407004099263108023673977368356329871255067001392721469355896149689862430809322908036964117601320960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6445014343343662996902961225200379567136574652403567841689826906851944961776732318112947734476384167174690301871182424856497861681703081843871422813806885013 : Int) * 818068358930 + (1 : Int) * 21797594638531668005904679696409734050313253429471389383319407004099263108023673977368356329871255067001392721469355896149689862430809322908036964117601320960) * (21797594638531668005904679696409734050313253429471389383319407004099263108023673977368356329871255067001392721469355896149689862430809322908036964117601320960 : Int) = (-6445014343317017797390487681443900131217744188793580713606597265221048585892987852914916787845883179183286610109037580497813289942561157783499905612597000341 : Int) * 21797594638531668005904679696409734050313253429471389383319407004099263108023673977368356329871255067001392721469355896149689862430809322908036964117601320960 * 818068358930 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082F04LogY) * q11EdgeS001G027082F04LogP6) / ((1 : Rat) - (q11EdgeS001G027082F04LogY ^ 2))))) + ((q11EdgeS001G027082F04LogUp - q11EdgeS001G027082F04LogDown) / q11EdgeS001G027082F04LogDown)) = N3.frac (-6445014343317017797390487681443900131217744188793580713606597265221048585892987852914916787845883179183286610109037580497813289942561157783499905612597000341) (21797594638531668005904679696409734050313253429471389383319407004099263108023673977368356329871255067001392721469355896149689862430809322908036964117601320960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G027082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21797594638531668005904679696409734050313253429471389383319407004099263108023673977368356329871255067001392721469355896149689862430809322908036964117601320960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2078780616620222855177371949807141690284085600802554071742954922113348303606383702980838425624013430309428474566398229231804834597664768496326157008896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6445014343317017797390487681443900131217744188793580713606597265221048585892987852914916787845883179183286610109037580497813289942561157783499905612597000341 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 21797594638531668005904679696409734050313253429471389383319407004099263108023673977368356329871255067001392721469355896149689862430809322908036964117601320960) * (2078780616620222855177371949807141690284085600802554071742954922113348303606383702980838425624013430309428474566398229231804834597664768496326157008896000000000000000000000 : Int) = (8030761075668699032133897880680252180066289827141325413238693177250646664766570257515649240706124514034662693330916443601409769002596282496102876669126631181341473277042043 : Int) * 21797594638531668005904679696409734050313253429471389383319407004099263108023673977368356329871255067001392721469355896149689862430809322908036964117601320960 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082F04LogY) * q11EdgeS001G027082F04LogP6) / ((1 : Rat) - (q11EdgeS001G027082F04LogY ^ 2))))) + ((q11EdgeS001G027082F04LogUp - q11EdgeS001G027082F04LogDown) / q11EdgeS001G027082F04LogDown)) + ((q11EdgeS001G027082F04LogK : Rat) * L2.hi)) = N3.frac (8030761075668699032133897880680252180066289827141325413238693177250646664766570257515649240706124514034662693330916443601409769002596282496102876669126631181341473277042043) (2078780616620222855177371949807141690284085600802554071742954922113348303606383702980838425624013430309428474566398229231804834597664768496326157008896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2078780616620222855177371949807141690284085600802554071742954922113348303606383702980838425624013430309428474566398229231804834597664768496326157008896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4247641676015 : Int) * 2078780616620222855177371949807141690284085600802554071742954922113348303606383702980838425624013430309428474566398229231804834597664768496326157008896000000000000000000000 ≤ (8030761075541530952230925479663863145425182434111907321604258466051836115453100826907141751063575205404920369512384980384118087033698584561119977496088010958158010963894917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 590624670091363810311967016064342877456081730242960067946589161346816996612564663984224006547382918241238358003854038820534615692400091005172895933000061526554955682414592 rfl
  have hInt115 : (8030761075541530952230925479663863145425182434111907321604258466051836115453100826907141751063575205404920369512384980384118087033698584561119977496088010958158010963894917 : Int) * 1099511627776 < ((4247641676015 : Int)+1) * 2078780616620222855177371949807141690284085600802554071742954922113348303606383702980838425624013430309428474566398229231804834597664768496326157008896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1488155946528859044865404933742798812828003870559594003796365760766531306993819038996614419076630512068190116562544190411270218905264677491153261075895938473445044317585407 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082F04LogY) * q11EdgeS001G027082F04LogP6) / ((1 : Rat) - (q11EdgeS001G027082F04LogY ^ 2))))) + ((q11EdgeS001G027082F04LogK : Rat) * L2.lo))) = N3.frac (4247641676015) 1099511627776 := root129_rdn_cert (4247641676015 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2078780616620222855177371949807141690284085600802554071742954922113348303606383702980838425624013430309428474566398229231804834597664768496326157008896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4247641676083 : Int)-1) * 2078780616620222855177371949807141690284085600802554071742954922113348303606383702980838425624013430309428474566398229231804834597664768496326157008896000000000000000000000 < (8030761075668699032133897880680252180066289827141325413238693177250646664766570257515649240706124514034662693330916443601409769002596282496102876669126631181341473277042043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1135105891802049295760990710907091301425628263512674904969252810445973585360804695034900211569869636663955717970619912097227158561061886222697990042489122138501709318586367 rfl
  have hInt119 : (8030761075668699032133897880680252180066289827141325413238693177250646664766570257515649240706124514034662693330916443601409769002596282496102876669126631181341473277042043 : Int) * 1099511627776 ≤ (4247641676083 : Int) * 2078780616620222855177371949807141690284085600802554071742954922113348303606383702980838425624013430309428474566398229231804834597664768496326157008896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 943674724818173559416381238900050388858457337289879166773702111667374718245579007945938214054143793645472756595778317134577676036602882273628166966406877861498290681413632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082F04LogY) * q11EdgeS001G027082F04LogP6) / ((1 : Rat) - (q11EdgeS001G027082F04LogY ^ 2))))) + ((q11EdgeS001G027082F04LogUp - q11EdgeS001G027082F04LogDown) / q11EdgeS001G027082F04LogDown)) + ((q11EdgeS001G027082F04LogK : Rat) * L2.hi))) = N3.frac (4247641676083) 1099511627776 := root129_rup_cert (4247641676083 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G027082F04LogPositive.lo = N3.frac (4247641676015) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G027082F04LogPositive.hi = N3.frac (4247641676083) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4247641676015 : Int) * 1099511627776 = (4247641676015 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082F04LogY) * q11EdgeS001G027082F04LogP6) / ((1 : Rat) - (q11EdgeS001G027082F04LogY ^ 2))))) + ((q11EdgeS001G027082F04LogK : Rat) * L2.lo))) = q11EdgeS001G027082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4247641676083 : Int) * 1099511627776 = (4247641676083 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G027082F04LogY * q11EdgeS001G027082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082F04LogY) * q11EdgeS001G027082F04LogP6) / ((1 : Rat) - (q11EdgeS001G027082F04LogY ^ 2))))) + ((q11EdgeS001G027082F04LogUp - q11EdgeS001G027082F04LogDown) / q11EdgeS001G027082F04LogDown)) + ((q11EdgeS001G027082F04LogK : Rat) * L2.hi))) = q11EdgeS001G027082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G027082F04LogValue : QI := ⟨((4247641676015 : Rat) / 1099511627776), ((4247641676083 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G027082F04LogValue_exact : logI q11EdgeS001G027082F04LogArgument = q11EdgeS001G027082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G027082F04LogArgument q11EdgeS001G027082F04LogK q11EdgeS001G027082F04LogPositive q11EdgeS001G027082F04LogValue q11EdgeS001G027082F04LogK_exact q11EdgeS001G027082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F04LogArgument = N3.frac (4675186361500164457674946667754679842134441) (98181391841682553141533422393886025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98181391841682553141533422393886025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98181391841682553141533422393886024999999 rfl
  have hInt7 : (0 : Int) * 98181391841682553141533422393886025000000 < (4675186361500164457674946667754679842134441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4675186361500164457674946667754679842134440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G027082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082F04LogPositive.lo = N3.frac (4247641676015) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G027082F04LogPositive.hi = N3.frac (4247641676083) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G027082F04LogValue.lo = N3.frac (4247641676015) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G027082F04LogValue.hi = N3.frac (4247641676083) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4247641676015 : Int) * 1099511627776 = (4247641676015 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G027082F04LogPositive.lo = q11EdgeS001G027082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4247641676083 : Int) * 1099511627776 = (4247641676083 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G027082F04LogPositive.hi = q11EdgeS001G027082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G027082F04AtanMagnitude : Rat := ((2161899918935199129229 : Rat) / 37082367887500000000)
def q11EdgeS001G027082F04AtanReduced : Rat := ((37082367887500000000 : Rat) / 2161899918935199129229)
def q11EdgeS001G027082F04AtanRatio : Rat := ((37082367887500000000 : Rat) / 2161899918935199129229)
def q11EdgeS001G027082F04AtanDown : Rat := ((18859566217 : Rat) / 1099511627776)
def q11EdgeS001G027082F04AtanUp : Rat := ((9429783109 : Rat) / 549755813888)
def q11EdgeS001G027082F04AtanIndex : Nat := 0
theorem q11EdgeS001G027082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G027082F04AtanArgument = q11EdgeS001G027082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G027082F04AtanArgument = N3.frac (2161899918935199129229) (37082367887500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt5 : (0 : Int) * 37082367887500000000 ≤ (2161899918935199129229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2161899918935199129229 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G027082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G027082F04AtanMagnitude = N3.frac (2161899918935199129229) (37082367887500000000) := rfl
  have hInt8 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2161899918935199129229 : Int) * 37082367887500000000 = (2161899918935199129229 : Int) * 37082367887500000000 := rfl
  have hBridge11 : q11EdgeS001G027082F04AtanArgument = q11EdgeS001G027082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G027082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G027082F04AtanMagnitude = q11EdgeS001G027082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G027082F04AtanMagnitude = N3.frac (2161899918935199129229) (37082367887500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt5 : (1 : Int) * 37082367887500000000 < (2161899918935199129229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2124817551047699129228 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G027082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2161899918935199129229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2161899918935199129229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 37082367887500000000 * (2161899918935199129229 : Int) = (37082367887500000000 : Int) * 1 * (2161899918935199129229 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G027082F04AtanMagnitude) = N3.frac (37082367887500000000) (2161899918935199129229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G027082F04AtanReduced = N3.frac (37082367887500000000) (2161899918935199129229) := rfl
  have hInt14 : (2161899918935199129229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2161899918935199129229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (37082367887500000000 : Int) * 2161899918935199129229 = (37082367887500000000 : Int) * 2161899918935199129229 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G027082F04AtanMagnitude) = q11EdgeS001G027082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G027082F04AtanIndex_exact : atIdx q11EdgeS001G027082F04AtanReduced = q11EdgeS001G027082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G027082F04AtanReduced = N3.frac (37082367887500000000) (2161899918935199129229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2161899918935199129229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2161899918935199129228 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (37082367887500000000 : Int) * 8 < (1 : Int) * 2161899918935199129229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1865240975835199129228 rfl
  have hBridge13 : q11EdgeS001G027082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G027082F04AtanIndex]
theorem q11EdgeS001G027082F04AtanRatio_exact : (q11EdgeS001G027082F04AtanReduced - (q11EdgeS001G027082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G027082F04AtanReduced * ((q11EdgeS001G027082F04AtanIndex : Rat) / 4)) = q11EdgeS001G027082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G027082F04AtanReduced = N3.frac (37082367887500000000) (2161899918935199129229) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G027082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G027082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G027082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G027082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2161899918935199129229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2161899918935199129229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((37082367887500000000 : Int) * 1 - (0 : Int) * 2161899918935199129229) * (2161899918935199129229 : Int) = (37082367887500000000 : Int) * 2161899918935199129229 * 1 := rfl
  have hBridge16 : (q11EdgeS001G027082F04AtanReduced - ((q11EdgeS001G027082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (37082367887500000000) (2161899918935199129229) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2161899918935199129229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37082367887500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2161899918935199129229 * 1 := rfl
  have hBridge22 : (q11EdgeS001G027082F04AtanReduced * ((q11EdgeS001G027082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G027082F04AtanReduced * ((q11EdgeS001G027082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2161899918935199129229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2161899918935199129229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (37082367887500000000 : Int) * 1 * (2161899918935199129229 : Int) = (37082367887500000000 : Int) * 2161899918935199129229 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082F04AtanReduced - ((q11EdgeS001G027082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082F04AtanReduced * ((q11EdgeS001G027082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (37082367887500000000) (2161899918935199129229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G027082F04AtanRatio = N3.frac (37082367887500000000) (2161899918935199129229) := rfl
  have hInt35 : (2161899918935199129229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2161899918935199129229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (37082367887500000000 : Int) * 2161899918935199129229 = (37082367887500000000 : Int) * 2161899918935199129229 := rfl
  have hBridge38 : ((q11EdgeS001G027082F04AtanReduced - ((q11EdgeS001G027082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082F04AtanReduced * ((q11EdgeS001G027082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G027082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G027082F04AtanDown_exact : rdn q11EdgeS001G027082F04AtanRatio = q11EdgeS001G027082F04AtanDown := by
  have hBridge1 : q11EdgeS001G027082F04AtanRatio = N3.frac (37082367887500000000) (2161899918935199129229) := rfl
  have hInt2 : 0 < (2161899918935199129229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18859566217 : Int) * 2161899918935199129229 ≤ (37082367887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2088275333424934343307 rfl
  have hInt4 : (37082367887500000000 : Int) * 1099511627776 < ((18859566217 : Int)+1) * 2161899918935199129229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73624585510264785921 rfl
  have hBridge5 : (rdn q11EdgeS001G027082F04AtanRatio) = N3.frac (18859566217) 1099511627776 := root129_rdn_cert (18859566217 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082F04AtanDown = N3.frac (18859566217) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18859566217 : Int) * 1099511627776 = (18859566217 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G027082F04AtanRatio) = q11EdgeS001G027082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G027082F04AtanUp_exact : rup q11EdgeS001G027082F04AtanRatio = q11EdgeS001G027082F04AtanUp := by
  have hBridge1 : q11EdgeS001G027082F04AtanRatio = N3.frac (37082367887500000000) (2161899918935199129229) := rfl
  have hInt2 : 0 < (2161899918935199129229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18859566218 : Int)-1) * 2161899918935199129229 < (37082367887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2088275333424934343306 rfl
  have hInt4 : (37082367887500000000 : Int) * 1099511627776 ≤ (18859566218 : Int) * 2161899918935199129229 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73624585510264785922 rfl
  have hBridge5 : (rup q11EdgeS001G027082F04AtanRatio) = N3.frac (18859566218) 1099511627776 := root129_rup_cert (18859566218 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082F04AtanUp = N3.frac (9429783109) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18859566218 : Int) * 549755813888 = (9429783109 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G027082F04AtanRatio) = q11EdgeS001G027082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G027082F04AtanH0 : Rat := ((8946618488764578805584115557713772957941468568789330303955308098861710824617123827131767905591572382897977459761412802444693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G027082F04AtanH1 : Rat := ((2466629610536725149414332266902782038569103467815450432298070201585687492497180604248244034119452923 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G027082F04AtanH2 : Rat := ((1224167758100770044575919336151189196301404327340503179646173056328601533813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G027082F04AtanH3 : Rat := ((144655560477883231734745804780162445112443040271519 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G027082F04AtanH4 : Rat := ((13294982866619880252548135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G027082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082F04AtanP1 : Rat := ((355683237893407691089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G027082F04AtanP2 : Rat := ((126510565718338448852640452682978050005921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G027082F04AtanP3 : Rat := ((44997687642425362166250042502318195658633025394534463388937969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G027082F04AtanP4 : Rat := ((16004923238374031567152417921576181669306156580803094893929185022474326068135058241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G027082F04AtanP5 : Rat := ((5692682919660319680997379183709070388097838057480515942998900048096224599308028294656272196306351714449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G027082F04AtanP6 : Rat := ((2024791893165280147947468706949553387077237451523532620602256869785421679397246533296682442965284921249684630724037729844961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G027082F04AtanH6_exact : hsum (-q11EdgeS001G027082F04AtanDown ^ 2) 6 0 = q11EdgeS001G027082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G027082F04AtanDown = N3.frac (18859566217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18859566217 : Int) * (18859566217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (355683237893407691089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanDown) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F04AtanDown ^ 2) = (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanDown) := pow_two q11EdgeS001G027082F04AtanDown
  have hBridge8 : (q11EdgeS001G027082F04AtanDown ^ 2) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F04AtanDown ^ 2)) = N3.frac (-355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G027082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G027082F04AtanH5_exact : hsum (-q11EdgeS001G027082F04AtanDown ^ 2) 5 1 = q11EdgeS001G027082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G027082F04AtanDown = N3.frac (18859566217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18859566217 : Int) * (18859566217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (355683237893407691089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanDown) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F04AtanDown ^ 2) = (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanDown) := pow_two q11EdgeS001G027082F04AtanDown
  have hBridge8 : (q11EdgeS001G027082F04AtanDown ^ 2) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F04AtanDown ^ 2)) = N3.frac (-355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-355683237893407691089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F04AtanDown ^ 2)) * q11EdgeS001G027082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082F04AtanDown ^ 2)) * q11EdgeS001G027082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082F04AtanDown ^ 2)) * q11EdgeS001G027082F04AtanH6)) = q11EdgeS001G027082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F04AtanDown ^ 2) 5 0 q11EdgeS001G027082F04AtanH6 q11EdgeS001G027082F04AtanH5 q11EdgeS001G027082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3f06358b60381f28 : q11EdgeS001G027082F04AtanH4 = N3.frac (13294982866619880252548135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G027082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F04AtanH4_exact : hsum (-q11EdgeS001G027082F04AtanDown ^ 2) 4 2 = q11EdgeS001G027082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G027082F04AtanDown = N3.frac (18859566217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18859566217 : Int) * (18859566217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (355683237893407691089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanDown) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F04AtanDown ^ 2) = (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanDown) := pow_two q11EdgeS001G027082F04AtanDown
  have hBridge8 : (q11EdgeS001G027082F04AtanDown ^ 2) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F04AtanDown ^ 2)) = N3.frac (-355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F04AtanH4 = N3.frac (13294982866619880252548135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3f06358b60381f28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-355683237893407691089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-355683237893407691089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F04AtanDown ^ 2)) * q11EdgeS001G027082F04AtanH5) = N3.frac (-355683237893407691089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-355683237893407691089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294982866619880252548135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082F04AtanDown ^ 2)) * q11EdgeS001G027082F04AtanH5)) = N3.frac (13294982866619880252548135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294982866619880252548135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294982866619880252548135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082F04AtanDown ^ 2)) * q11EdgeS001G027082F04AtanH5)) = q11EdgeS001G027082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F04AtanDown ^ 2) 4 1 q11EdgeS001G027082F04AtanH5 q11EdgeS001G027082F04AtanH4 q11EdgeS001G027082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_17d7d6b507dd904e : q11EdgeS001G027082F04AtanH3 = N3.frac (144655560477883231734745804780162445112443040271519) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G027082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F04AtanH3_exact : hsum (-q11EdgeS001G027082F04AtanDown ^ 2) 3 3 = q11EdgeS001G027082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G027082F04AtanDown = N3.frac (18859566217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18859566217 : Int) * (18859566217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (355683237893407691089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanDown) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F04AtanDown ^ 2) = (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanDown) := pow_two q11EdgeS001G027082F04AtanDown
  have hBridge8 : (q11EdgeS001G027082F04AtanDown ^ 2) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F04AtanDown ^ 2)) = N3.frac (-355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F04AtanH3 = N3.frac (144655560477883231734745804780162445112443040271519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_17d7d6b507dd904e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F04AtanH4 = N3.frac (13294982866619880252548135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3f06358b60381f28
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-355683237893407691089 : Int) * (13294982866619880252548135 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-4728802553736738202713379821367690499183069015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F04AtanDown ^ 2)) * q11EdgeS001G027082F04AtanH4) = N3.frac (-4728802553736738202713379821367690499183069015) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-4728802553736738202713379821367690499183069015 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144655560477883231734745804780162445112443040271519 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082F04AtanDown ^ 2)) * q11EdgeS001G027082F04AtanH4)) = N3.frac (144655560477883231734745804780162445112443040271519) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144655560477883231734745804780162445112443040271519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144655560477883231734745804780162445112443040271519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082F04AtanDown ^ 2)) * q11EdgeS001G027082F04AtanH4)) = q11EdgeS001G027082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F04AtanDown ^ 2) 3 2 q11EdgeS001G027082F04AtanH4 q11EdgeS001G027082F04AtanH3 q11EdgeS001G027082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8fd8ff21ba690476 : q11EdgeS001G027082F04AtanH2 = N3.frac (1224167758100770044575919336151189196301404327340503179646173056328601533813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G027082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F04AtanH2_exact : hsum (-q11EdgeS001G027082F04AtanDown ^ 2) 2 4 = q11EdgeS001G027082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G027082F04AtanDown = N3.frac (18859566217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18859566217 : Int) * (18859566217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (355683237893407691089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanDown) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F04AtanDown ^ 2) = (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanDown) := pow_two q11EdgeS001G027082F04AtanDown
  have hBridge8 : (q11EdgeS001G027082F04AtanDown ^ 2) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F04AtanDown ^ 2)) = N3.frac (-355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F04AtanH2 = N3.frac (1224167758100770044575919336151189196301404327340503179646173056328601533813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8fd8ff21ba690476
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F04AtanH3 = N3.frac (144655560477883231734745804780162445112443040271519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_17d7d6b507dd904e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-355683237893407691089 : Int) * (144655560477883231734745804780162445112443040271519 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-51451558130059165061166372730667033408402638860151666420008233436794191 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F04AtanDown ^ 2)) * q11EdgeS001G027082F04AtanH3) = N3.frac (-51451558130059165061166372730667033408402638860151666420008233436794191) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-51451558130059165061166372730667033408402638860151666420008233436794191 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224167758100770044575919336151189196301404327340503179646173056328601533813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082F04AtanDown ^ 2)) * q11EdgeS001G027082F04AtanH3)) = N3.frac (1224167758100770044575919336151189196301404327340503179646173056328601533813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224167758100770044575919336151189196301404327340503179646173056328601533813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224167758100770044575919336151189196301404327340503179646173056328601533813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082F04AtanDown ^ 2)) * q11EdgeS001G027082F04AtanH3)) = q11EdgeS001G027082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F04AtanDown ^ 2) 2 3 q11EdgeS001G027082F04AtanH3 q11EdgeS001G027082F04AtanH2 q11EdgeS001G027082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5562f27b9d885e91 : q11EdgeS001G027082F04AtanH1 = N3.frac (2466629610536725149414332266902782038569103467815450432298070201585687492497180604248244034119452923) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G027082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F04AtanH1_exact : hsum (-q11EdgeS001G027082F04AtanDown ^ 2) 1 5 = q11EdgeS001G027082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G027082F04AtanDown = N3.frac (18859566217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18859566217 : Int) * (18859566217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (355683237893407691089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanDown) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F04AtanDown ^ 2) = (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanDown) := pow_two q11EdgeS001G027082F04AtanDown
  have hBridge8 : (q11EdgeS001G027082F04AtanDown ^ 2) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F04AtanDown ^ 2)) = N3.frac (-355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F04AtanH1 = N3.frac (2466629610536725149414332266902782038569103467815450432298070201585687492497180604248244034119452923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5562f27b9d885e91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F04AtanH2 = N3.frac (1224167758100770044575919336151189196301404327340503179646173056328601533813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8fd8ff21ba690476
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-355683237893407691089 : Int) * (1224167758100770044575919336151189196301404327340503179646173056328601533813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-435415951925995751917803723050653797020255506483516990762855448976290779459231028277176292292357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F04AtanDown ^ 2)) * q11EdgeS001G027082F04AtanH2) = N3.frac (-435415951925995751917803723050653797020255506483516990762855448976290779459231028277176292292357) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-435415951925995751917803723050653797020255506483516990762855448976290779459231028277176292292357 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466629610536725149414332266902782038569103467815450432298070201585687492497180604248244034119452923 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082F04AtanDown ^ 2)) * q11EdgeS001G027082F04AtanH2)) = N3.frac (2466629610536725149414332266902782038569103467815450432298070201585687492497180604248244034119452923) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466629610536725149414332266902782038569103467815450432298070201585687492497180604248244034119452923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466629610536725149414332266902782038569103467815450432298070201585687492497180604248244034119452923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082F04AtanDown ^ 2)) * q11EdgeS001G027082F04AtanH2)) = q11EdgeS001G027082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F04AtanDown ^ 2) 1 4 q11EdgeS001G027082F04AtanH2 q11EdgeS001G027082F04AtanH1 q11EdgeS001G027082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ecb489b2a0939236 : q11EdgeS001G027082F04AtanH0 = N3.frac (8946618488764578805584115557713772957941468568789330303955308098861710824617123827131767905591572382897977459761412802444693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G027082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F04AtanH0_exact : hsum (-q11EdgeS001G027082F04AtanDown ^ 2) 0 6 = q11EdgeS001G027082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G027082F04AtanDown = N3.frac (18859566217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18859566217 : Int) * (18859566217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (355683237893407691089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanDown) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F04AtanDown ^ 2) = (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanDown) := pow_two q11EdgeS001G027082F04AtanDown
  have hBridge8 : (q11EdgeS001G027082F04AtanDown ^ 2) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F04AtanDown ^ 2)) = N3.frac (-355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F04AtanH0 = N3.frac (8946618488764578805584115557713772957941468568789330303955308098861710824617123827131767905591572382897977459761412802444693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ecb489b2a0939236
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F04AtanH1 = N3.frac (2466629610536725149414332266902782038569103467815450432298070201585687492497180604248244034119452923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5562f27b9d885e91
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-355683237893407691089 : Int) * (2466629610536725149414332266902782038569103467815450432298070201585687492497180604248244034119452923 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-877338806559457573644373276663186610962003363929168002926571551633185671230912259953243524105203027427031124157262103147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F04AtanDown ^ 2)) * q11EdgeS001G027082F04AtanH1) = N3.frac (-877338806559457573644373276663186610962003363929168002926571551633185671230912259953243524105203027427031124157262103147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-877338806559457573644373276663186610962003363929168002926571551633185671230912259953243524105203027427031124157262103147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946618488764578805584115557713772957941468568789330303955308098861710824617123827131767905591572382897977459761412802444693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082F04AtanDown ^ 2)) * q11EdgeS001G027082F04AtanH1)) = N3.frac (8946618488764578805584115557713772957941468568789330303955308098861710824617123827131767905591572382897977459761412802444693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946618488764578805584115557713772957941468568789330303955308098861710824617123827131767905591572382897977459761412802444693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946618488764578805584115557713772957941468568789330303955308098861710824617123827131767905591572382897977459761412802444693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082F04AtanDown ^ 2)) * q11EdgeS001G027082F04AtanH1)) = q11EdgeS001G027082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F04AtanDown ^ 2) 0 5 q11EdgeS001G027082F04AtanH1 q11EdgeS001G027082F04AtanH0 q11EdgeS001G027082F04AtanH1_exact hBridge33
theorem q11EdgeS001G027082F04AtanP0_exact : (q11EdgeS001G027082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G027082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G027082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1e51da8c210a632f : q11EdgeS001G027082F04AtanP1 = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G027082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F04AtanP1_exact : (q11EdgeS001G027082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G027082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G027082F04AtanP1 = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1e51da8c210a632f
  have hBridge2 : q11EdgeS001G027082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082F04AtanDown = N3.frac (18859566217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18859566217 : Int) * (18859566217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (355683237893407691089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanDown) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F04AtanDown ^ 2) = (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanDown) := pow_two q11EdgeS001G027082F04AtanDown
  have hBridge10 : (q11EdgeS001G027082F04AtanDown ^ 2) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (355683237893407691089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (355683237893407691089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F04AtanP0 * (q11EdgeS001G027082F04AtanDown ^ 2)) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (355683237893407691089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (355683237893407691089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F04AtanP0 * (q11EdgeS001G027082F04AtanDown ^ 2)) = q11EdgeS001G027082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F04AtanDown ^ 2) 0 q11EdgeS001G027082F04AtanP0 q11EdgeS001G027082F04AtanP1 q11EdgeS001G027082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_747a260a304c5732 : q11EdgeS001G027082F04AtanP2 = N3.frac (126510565718338448852640452682978050005921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G027082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F04AtanP2_exact : (q11EdgeS001G027082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G027082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G027082F04AtanP2 = N3.frac (126510565718338448852640452682978050005921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_747a260a304c5732
  have hBridge2 : q11EdgeS001G027082F04AtanP1 = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1e51da8c210a632f
  have hBridge3 : q11EdgeS001G027082F04AtanDown = N3.frac (18859566217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18859566217 : Int) * (18859566217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (355683237893407691089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanDown) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F04AtanDown ^ 2) = (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanDown) := pow_two q11EdgeS001G027082F04AtanDown
  have hBridge10 : (q11EdgeS001G027082F04AtanDown ^ 2) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (355683237893407691089 : Int) * (355683237893407691089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (126510565718338448852640452682978050005921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F04AtanP1 * (q11EdgeS001G027082F04AtanDown ^ 2)) = N3.frac (126510565718338448852640452682978050005921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126510565718338448852640452682978050005921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (126510565718338448852640452682978050005921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F04AtanP1 * (q11EdgeS001G027082F04AtanDown ^ 2)) = q11EdgeS001G027082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F04AtanDown ^ 2) 1 q11EdgeS001G027082F04AtanP1 q11EdgeS001G027082F04AtanP2 q11EdgeS001G027082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_64b87f84f6d8253e : q11EdgeS001G027082F04AtanP3 = N3.frac (44997687642425362166250042502318195658633025394534463388937969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G027082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F04AtanP3_exact : (q11EdgeS001G027082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G027082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G027082F04AtanP3 = N3.frac (44997687642425362166250042502318195658633025394534463388937969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_64b87f84f6d8253e
  have hBridge2 : q11EdgeS001G027082F04AtanP2 = N3.frac (126510565718338448852640452682978050005921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_747a260a304c5732
  have hBridge3 : q11EdgeS001G027082F04AtanDown = N3.frac (18859566217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18859566217 : Int) * (18859566217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (355683237893407691089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanDown) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F04AtanDown ^ 2) = (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanDown) := pow_two q11EdgeS001G027082F04AtanDown
  have hBridge10 : (q11EdgeS001G027082F04AtanDown ^ 2) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (126510565718338448852640452682978050005921 : Int) * (355683237893407691089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (44997687642425362166250042502318195658633025394534463388937969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F04AtanP2 * (q11EdgeS001G027082F04AtanDown ^ 2)) = N3.frac (44997687642425362166250042502318195658633025394534463388937969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44997687642425362166250042502318195658633025394534463388937969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (44997687642425362166250042502318195658633025394534463388937969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F04AtanP2 * (q11EdgeS001G027082F04AtanDown ^ 2)) = q11EdgeS001G027082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F04AtanDown ^ 2) 2 q11EdgeS001G027082F04AtanP2 q11EdgeS001G027082F04AtanP3 q11EdgeS001G027082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3b7b5940c0a23633 : q11EdgeS001G027082F04AtanP4 = N3.frac (16004923238374031567152417921576181669306156580803094893929185022474326068135058241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G027082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F04AtanP4_exact : (q11EdgeS001G027082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G027082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G027082F04AtanP4 = N3.frac (16004923238374031567152417921576181669306156580803094893929185022474326068135058241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3b7b5940c0a23633
  have hBridge2 : q11EdgeS001G027082F04AtanP3 = N3.frac (44997687642425362166250042502318195658633025394534463388937969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_64b87f84f6d8253e
  have hBridge3 : q11EdgeS001G027082F04AtanDown = N3.frac (18859566217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18859566217 : Int) * (18859566217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (355683237893407691089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanDown) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F04AtanDown ^ 2) = (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanDown) := pow_two q11EdgeS001G027082F04AtanDown
  have hBridge10 : (q11EdgeS001G027082F04AtanDown ^ 2) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44997687642425362166250042502318195658633025394534463388937969 : Int) * (355683237893407691089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (16004923238374031567152417921576181669306156580803094893929185022474326068135058241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F04AtanP3 * (q11EdgeS001G027082F04AtanDown ^ 2)) = N3.frac (16004923238374031567152417921576181669306156580803094893929185022474326068135058241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16004923238374031567152417921576181669306156580803094893929185022474326068135058241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (16004923238374031567152417921576181669306156580803094893929185022474326068135058241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F04AtanP3 * (q11EdgeS001G027082F04AtanDown ^ 2)) = q11EdgeS001G027082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F04AtanDown ^ 2) 3 q11EdgeS001G027082F04AtanP3 q11EdgeS001G027082F04AtanP4 q11EdgeS001G027082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_73a3cf1df8c08412 : q11EdgeS001G027082F04AtanP5 = N3.frac (5692682919660319680997379183709070388097838057480515942998900048096224599308028294656272196306351714449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G027082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F04AtanP5_exact : (q11EdgeS001G027082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G027082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G027082F04AtanP5 = N3.frac (5692682919660319680997379183709070388097838057480515942998900048096224599308028294656272196306351714449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_73a3cf1df8c08412
  have hBridge2 : q11EdgeS001G027082F04AtanP4 = N3.frac (16004923238374031567152417921576181669306156580803094893929185022474326068135058241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3b7b5940c0a23633
  have hBridge3 : q11EdgeS001G027082F04AtanDown = N3.frac (18859566217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18859566217 : Int) * (18859566217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (355683237893407691089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanDown) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F04AtanDown ^ 2) = (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanDown) := pow_two q11EdgeS001G027082F04AtanDown
  have hBridge10 : (q11EdgeS001G027082F04AtanDown ^ 2) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16004923238374031567152417921576181669306156580803094893929185022474326068135058241 : Int) * (355683237893407691089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5692682919660319680997379183709070388097838057480515942998900048096224599308028294656272196306351714449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F04AtanP4 * (q11EdgeS001G027082F04AtanDown ^ 2)) = N3.frac (5692682919660319680997379183709070388097838057480515942998900048096224599308028294656272196306351714449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5692682919660319680997379183709070388097838057480515942998900048096224599308028294656272196306351714449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5692682919660319680997379183709070388097838057480515942998900048096224599308028294656272196306351714449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F04AtanP4 * (q11EdgeS001G027082F04AtanDown ^ 2)) = q11EdgeS001G027082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F04AtanDown ^ 2) 4 q11EdgeS001G027082F04AtanP4 q11EdgeS001G027082F04AtanP5 q11EdgeS001G027082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6851348d4581f816 : q11EdgeS001G027082F04AtanP6 = N3.frac (2024791893165280147947468706949553387077237451523532620602256869785421679397246533296682442965284921249684630724037729844961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G027082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F04AtanP6_exact : (q11EdgeS001G027082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G027082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G027082F04AtanP6 = N3.frac (2024791893165280147947468706949553387077237451523532620602256869785421679397246533296682442965284921249684630724037729844961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6851348d4581f816
  have hBridge2 : q11EdgeS001G027082F04AtanP5 = N3.frac (5692682919660319680997379183709070388097838057480515942998900048096224599308028294656272196306351714449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_73a3cf1df8c08412
  have hBridge3 : q11EdgeS001G027082F04AtanDown = N3.frac (18859566217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18859566217 : Int) * (18859566217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (355683237893407691089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanDown) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F04AtanDown ^ 2) = (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanDown) := pow_two q11EdgeS001G027082F04AtanDown
  have hBridge10 : (q11EdgeS001G027082F04AtanDown ^ 2) = N3.frac (355683237893407691089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5692682919660319680997379183709070388097838057480515942998900048096224599308028294656272196306351714449 : Int) * (355683237893407691089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2024791893165280147947468706949553387077237451523532620602256869785421679397246533296682442965284921249684630724037729844961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F04AtanP5 * (q11EdgeS001G027082F04AtanDown ^ 2)) = N3.frac (2024791893165280147947468706949553387077237451523532620602256869785421679397246533296682442965284921249684630724037729844961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2024791893165280147947468706949553387077237451523532620602256869785421679397246533296682442965284921249684630724037729844961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2024791893165280147947468706949553387077237451523532620602256869785421679397246533296682442965284921249684630724037729844961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F04AtanP5 * (q11EdgeS001G027082F04AtanDown ^ 2)) = q11EdgeS001G027082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F04AtanDown ^ 2) 5 q11EdgeS001G027082F04AtanP5 q11EdgeS001G027082F04AtanP6 q11EdgeS001G027082F04AtanP5_exact hBridge19
def q11EdgeS001G027082F04AtanSeries : QI := ⟨((2651756383315354968225431496452934674895772222893660810589845404812974611154976021906369179152766723297471477942285484761521417324963994997787547458677381667023 : Rat) / (45045 * 2 ^ 520)), ((2651756383455974131674680000324237354169187105076130029684551397660671688310875505948363175366820859539366798354607797933340918453036153835043036846223570626353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G027082F04AtanShifted : QI := ⟨((2651756383315354968225431496452934674895772222893660810589845404812974611154976021906369179152766723297471477942285484761521417324963994997787547458677381667023 : Rat) / (45045 * 2 ^ 520)), ((2651756383455974131674680000324237354169187105076130029684551397660671688310875505948363175366820859539366798354607797933340918453036153835043036846223570626353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G027082F04AtanPositive : QI := ⟨((4581696356566733668456243048076660979644073149069570697669083423844718749281938585184266142402396200851165191585934453302567752453727803476351726745915562936318119658099124307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4581696356569415766162509652125824053485202722623018852362199807885266788862690643219916891188453151962225278178538334456517495381176940152433591851757471954084566587285624749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G027082F04AtanValue : QI := ⟨((854125554609 : Rat) / 549755813888), ((427062777305 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_60f23a5fa575d3d1 : q11EdgeS001G027082F04AtanSeries.lo = N3.frac (2651756383315354968225431496452934674895772222893660810589845404812974611154976021906369179152766723297471477942285484761521417324963994997787547458677381667023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1697d359336b9141 : q11EdgeS001G027082F04AtanSeries.hi = N3.frac (2651756383455974131674680000324237354169187105076130029684551397660671688310875505948363175366820859539366798354607797933340918453036153835043036846223570626353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F04AtanSeries_exact : atser q11EdgeS001G027082F04AtanRatio = q11EdgeS001G027082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G027082F04AtanRatio q11EdgeS001G027082F04AtanDown q11EdgeS001G027082F04AtanUp q11EdgeS001G027082F04AtanH0 q11EdgeS001G027082F04AtanP6 q11EdgeS001G027082F04AtanSeries
    q11EdgeS001G027082F04AtanDown_exact q11EdgeS001G027082F04AtanUp_exact q11EdgeS001G027082F04AtanH0_exact q11EdgeS001G027082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F04AtanDown = N3.frac (18859566217) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G027082F04AtanUp = N3.frac (9429783109) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G027082F04AtanH0 = N3.frac (8946618488764578805584115557713772957941468568789330303955308098861710824617123827131767905591572382897977459761412802444693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ecb489b2a0939236
  have hBridge7 : q11EdgeS001G027082F04AtanP6 = N3.frac (2024791893165280147947468706949553387077237451523532620602256869785421679397246533296682442965284921249684630724037729844961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6851348d4581f816
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (18859566217 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18859566217 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G027082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (18859566217 : Int) * (8946618488764578805584115557713772957941468568789330303955308098861710824617123827131767905591572382897977459761412802444693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (168729343807092044508028396724082786233201082483306594390529870099118817622772320489880037999779663912412884257743817769177227113736381 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanH0) = N3.frac (168729343807092044508028396724082786233201082483306594390529870099118817622772320489880037999779663912412884257743817769177227113736381) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18859566217 : Int) * (2024791893165280147947468706949553387077237451523532620602256869785421679397246533296682442965284921249684630724037729844961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (38186696784795390675570842716250470182159791810440390992007801855361306743859715642182477839525116804580057683507182219617399123282537 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanP6) = N3.frac (38186696784795390675570842716250470182159791810440390992007801855361306743859715642182477839525116804580057683507182219617399123282537) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (38186696784795390675570842716250470182159791810440390992007801855361306743859715642182477839525116804580057683507182219617399123282537 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (38186696784795390675570842716250470182159791810440390992007801855361306743859715642182477839525116804580057683507182219617399123282537 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanP6) / (13 : Rat)) = N3.frac (38186696784795390675570842716250470182159791810440390992007801855361306743859715642182477839525116804580057683507182219617399123282537) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((168729343807092044508028396724082786233201082483306594390529870099118817622772320489880037999779663912412884257743817769177227113736381 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (38186696784795390675570842716250470182159791810440390992007801855361306743859715642182477839525116804580057683507182219617399123282537 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2651756383315354968225431496452934674895772222893660810589845404812974611154976021906369179152766723297471477942285484761521417324963994997787547458677381667023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanH0) - ((q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanP6) / (13 : Rat))) = N3.frac (2651756383315354968225431496452934674895772222893660810589845404812974611154976021906369179152766723297471477942285484761521417324963994997787547458677381667023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((168729343807092044508028396724082786233201082483306594390529870099118817622772320489880037999779663912412884257743817769177227113736381 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (38186696784795390675570842716250470182159791810440390992007801855361306743859715642182477839525116804580057683507182219617399123282537 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2651756383315354968225696130261653306953153928833684426348207772170220963064550635973226833008501671126871802513713393820977157124710699770569496034601729648433 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanH0) + ((q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanP6) / (13 : Rat))) = N3.frac (2651756383315354968225696130261653306953153928833684426348207772170220963064550635973226833008501671126871802513713393820977157124710699770569496034601729648433) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9429783109 : Int) * 1099511627776 - (18859566217 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G027082F04AtanUp - q11EdgeS001G027082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2651756383315354968225696130261653306953153928833684426348207772170220963064550635973226833008501671126871802513713393820977157124710699770569496034601729648433 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2651756383455974131674680000324237354169187105076130029684551397660671688310875505948363175366820859539366798354607797933340918453036153835043036846223570626353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanH0) + ((q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G027082F04AtanUp - q11EdgeS001G027082F04AtanDown)) = N3.frac (2651756383455974131674680000324237354169187105076130029684551397660671688310875505948363175366820859539366798354607797933340918453036153835043036846223570626353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G027082F04AtanSeries.lo = N3.frac (2651756383315354968225431496452934674895772222893660810589845404812974611154976021906369179152766723297471477942285484761521417324963994997787547458677381667023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60f23a5fa575d3d1
  have hBridge52 : q11EdgeS001G027082F04AtanSeries.hi = N3.frac (2651756383455974131674680000324237354169187105076130029684551397660671688310875505948363175366820859539366798354607797933340918453036153835043036846223570626353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1697d359336b9141
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2651756383315354968225431496452934674895772222893660810589845404812974611154976021906369179152766723297471477942285484761521417324963994997787547458677381667023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2651756383315354968225431496452934674895772222893660810589845404812974611154976021906369179152766723297471477942285484761521417324963994997787547458677381667023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanH0) - ((q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanP6) / (13 : Rat))) = q11EdgeS001G027082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2651756383455974131674680000324237354169187105076130029684551397660671688310875505948363175366820859539366798354607797933340918453036153835043036846223570626353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2651756383455974131674680000324237354169187105076130029684551397660671688310875505948363175366820859539366798354607797933340918453036153835043036846223570626353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanH0) + ((q11EdgeS001G027082F04AtanDown * q11EdgeS001G027082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G027082F04AtanUp - q11EdgeS001G027082F04AtanDown)) = q11EdgeS001G027082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5139fe66067a3210 : q11EdgeS001G027082F04AtanShifted.lo = N3.frac (2651756383315354968225431496452934674895772222893660810589845404812974611154976021906369179152766723297471477942285484761521417324963994997787547458677381667023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_97688d368db2ce72 : q11EdgeS001G027082F04AtanShifted.hi = N3.frac (2651756383455974131674680000324237354169187105076130029684551397660671688310875505948363175366820859539366798354607797933340918453036153835043036846223570626353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F04AtanShifted_exact : atanS q11EdgeS001G027082F04AtanReduced = q11EdgeS001G027082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G027082F04AtanReduced q11EdgeS001G027082F04AtanRatio q11EdgeS001G027082F04AtanIndex q11EdgeS001G027082F04AtanSeries q11EdgeS001G027082F04AtanShifted
    q11EdgeS001G027082F04AtanIndex_exact q11EdgeS001G027082F04AtanRatio_exact q11EdgeS001G027082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F04AtanSeries.lo = N3.frac (2651756383315354968225431496452934674895772222893660810589845404812974611154976021906369179152766723297471477942285484761521417324963994997787547458677381667023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60f23a5fa575d3d1
  have hBridge5 : q11EdgeS001G027082F04AtanSeries.hi = N3.frac (2651756383455974131674680000324237354169187105076130029684551397660671688310875505948363175366820859539366798354607797933340918453036153835043036846223570626353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1697d359336b9141
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2651756383315354968225431496452934674895772222893660810589845404812974611154976021906369179152766723297471477942285484761521417324963994997787547458677381667023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2651756383315354968225431496452934674895772222893660810589845404812974611154976021906369179152766723297471477942285484761521417324963994997787547458677381667023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G027082F04AtanSeries.lo) = N3.frac (2651756383315354968225431496452934674895772222893660810589845404812974611154976021906369179152766723297471477942285484761521417324963994997787547458677381667023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2651756383455974131674680000324237354169187105076130029684551397660671688310875505948363175366820859539366798354607797933340918453036153835043036846223570626353 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2651756383455974131674680000324237354169187105076130029684551397660671688310875505948363175366820859539366798354607797933340918453036153835043036846223570626353 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G027082F04AtanSeries.hi) = N3.frac (2651756383455974131674680000324237354169187105076130029684551397660671688310875505948363175366820859539366798354607797933340918453036153835043036846223570626353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G027082F04AtanShifted.lo = N3.frac (2651756383315354968225431496452934674895772222893660810589845404812974611154976021906369179152766723297471477942285484761521417324963994997787547458677381667023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5139fe66067a3210
  have hBridge17 : q11EdgeS001G027082F04AtanShifted.hi = N3.frac (2651756383455974131674680000324237354169187105076130029684551397660671688310875505948363175366820859539366798354607797933340918453036153835043036846223570626353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97688d368db2ce72
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2651756383315354968225431496452934674895772222893660810589845404812974611154976021906369179152766723297471477942285484761521417324963994997787547458677381667023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2651756383315354968225431496452934674895772222893660810589845404812974611154976021906369179152766723297471477942285484761521417324963994997787547458677381667023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G027082F04AtanSeries.lo) = q11EdgeS001G027082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2651756383455974131674680000324237354169187105076130029684551397660671688310875505948363175366820859539366798354607797933340918453036153835043036846223570626353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2651756383455974131674680000324237354169187105076130029684551397660671688310875505948363175366820859539366798354607797933340918453036153835043036846223570626353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G027082F04AtanSeries.hi) = q11EdgeS001G027082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G027082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a656179b869468e0 : q11EdgeS001G027082F04AtanPositive.lo = N3.frac (4581696356566733668456243048076660979644073149069570697669083423844718749281938585184266142402396200851165191585934453302567752453727803476351726745915562936318119658099124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_20399e5af6a010d1 : q11EdgeS001G027082F04AtanPositive.hi = N3.frac (4581696356569415766162509652125824053485202722623018852362199807885266788862690643219916891188453151962225278178538334456517495381176940152433591851757471954084566587285624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F04AtanPositive_exact : atanP q11EdgeS001G027082F04AtanMagnitude = q11EdgeS001G027082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G027082F04AtanMagnitude q11EdgeS001G027082F04AtanReduced q11EdgeS001G027082F04AtanShifted q11EdgeS001G027082F04AtanPositive
    q11EdgeS001G027082F04AtanReduced_exact q11EdgeS001G027082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F04AtanMagnitude = N3.frac (2161899918935199129229) (37082367887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt7 : (1 : Int) * 37082367887500000000 < (2161899918935199129229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2124817551047699129228 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G027082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G027082F04AtanShifted.lo = N3.frac (2651756383315354968225431496452934674895772222893660810589845404812974611154976021906369179152766723297471477942285484761521417324963994997787547458677381667023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5139fe66067a3210
  have hBridge24 : q11EdgeS001G027082F04AtanShifted.hi = N3.frac (2651756383455974131674680000324237354169187105076130029684551397660671688310875505948363175366820859539366798354607797933340918453036153835043036846223570626353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97688d368db2ce72
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2651756383455974131674680000324237354169187105076130029684551397660671688310875505948363175366820859539366798354607797933340918453036153835043036846223570626353 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4581696356566733668456243048076660979644073149069570697669083423844718749281938585184266142402396200851165191585934453302567752453727803476351726745915562936318119658099124307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082F04AtanShifted.hi) = N3.frac (4581696356566733668456243048076660979644073149069570697669083423844718749281938585184266142402396200851165191585934453302567752453727803476351726745915562936318119658099124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2651756383315354968225431496452934674895772222893660810589845404812974611154976021906369179152766723297471477942285484761521417324963994997787547458677381667023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4581696356569415766162509652125824053485202722623018852362199807885266788862690643219916891188453151962225278178538334456517495381176940152433591851757471954084566587285624749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082F04AtanShifted.lo) = N3.frac (4581696356569415766162509652125824053485202722623018852362199807885266788862690643219916891188453151962225278178538334456517495381176940152433591851757471954084566587285624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G027082F04AtanPositive.lo = N3.frac (4581696356566733668456243048076660979644073149069570697669083423844718749281938585184266142402396200851165191585934453302567752453727803476351726745915562936318119658099124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a656179b869468e0
  have hBridge46 : q11EdgeS001G027082F04AtanPositive.hi = N3.frac (4581696356569415766162509652125824053485202722623018852362199807885266788862690643219916891188453151962225278178538334456517495381176940152433591851757471954084566587285624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20399e5af6a010d1
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4581696356566733668456243048076660979644073149069570697669083423844718749281938585184266142402396200851165191585934453302567752453727803476351726745915562936318119658099124307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4581696356566733668456243048076660979644073149069570697669083423844718749281938585184266142402396200851165191585934453302567752453727803476351726745915562936318119658099124307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082F04AtanShifted.hi) = q11EdgeS001G027082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4581696356569415766162509652125824053485202722623018852362199807885266788862690643219916891188453151962225278178538334456517495381176940152433591851757471954084566587285624749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4581696356569415766162509652125824053485202722623018852362199807885266788862690643219916891188453151962225278178538334456517495381176940152433591851757471954084566587285624749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082F04AtanShifted.lo) = q11EdgeS001G027082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G027082F04AtanValue_exact : atanI q11EdgeS001G027082F04AtanArgument = q11EdgeS001G027082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G027082F04AtanArgument q11EdgeS001G027082F04AtanMagnitude q11EdgeS001G027082F04AtanPositive q11EdgeS001G027082F04AtanValue
    q11EdgeS001G027082F04AtanMagnitude_exact q11EdgeS001G027082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F04AtanArgument = N3.frac (2161899918935199129229) (37082367887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt7 : (0 : Int) * 37082367887500000000 ≤ (2161899918935199129229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2161899918935199129229 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G027082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082F04AtanPositive.lo = N3.frac (4581696356566733668456243048076660979644073149069570697669083423844718749281938585184266142402396200851165191585934453302567752453727803476351726745915562936318119658099124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a656179b869468e0
  have hBridge10 : q11EdgeS001G027082F04AtanPositive.hi = N3.frac (4581696356569415766162509652125824053485202722623018852362199807885266788862690643219916891188453151962225278178538334456517495381176940152433591851757471954084566587285624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20399e5af6a010d1
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1708251109218 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4581696356566733668456243048076660979644073149069570697669083423844718749281938585184266142402396200851165191585934453302567752453727803476351726745915562936318119658099124307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2768818769422582449151095173657030832474678466692992849946344409721644631231322884378790652352284620826434984552047663237230687387859290773772453472117602240112748749737951232 rfl
  have hInt13 : (4581696356566733668456243048076660979644073149069570697669083423844718749281938585184266142402396200851165191585934453302567752453727803476351726745915562936318119658099124307 : Int) * 1099511627776 < ((1708251109218 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 180178829231051761543787424214953243757294352587204218899152783796162305949648422115547373824122434350798829178471204734973139034328859827971217033151236159887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G027082F04AtanPositive.lo) = N3.frac (1708251109218) 1099511627776 := root129_rdn_cert (1708251109218 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1708251109220 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4581696356569415766162509652125824053485202722623018852362199807885266788862690643219916891188453151962225278178538334456517495381176940152433591851757471954084566587285624749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2768818785640417972379176625317108992527206751664644939738970202762209623090727415075186914937205132026607900776059893121370599130344688530320694010528130745878453218101428223 rfl
  have hInt17 : (4581696356569415766162509652125824053485202722623018852362199807885266788862690643219916891188453151962225278178538334456517495381176940152433591851757471954084566587285624749 : Int) * 1099511627776 ≤ (1708251109220 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 180178813013216238315705972554875083704766067615552129106526990755597314090243891419151111239201923150625912954458974850833227291843462071422976494740707654121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G027082F04AtanPositive.hi) = N3.frac (1708251109220) 1099511627776 := root129_rup_cert (1708251109220 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G027082F04AtanValue.lo = N3.frac (854125554609) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G027082F04AtanValue.hi = N3.frac (427062777305) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1708251109218 : Int) * 549755813888 = (854125554609 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G027082F04AtanPositive.lo) = q11EdgeS001G027082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1708251109220 : Int) * 274877906944 = (427062777305 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G027082F04AtanPositive.hi) = q11EdgeS001G027082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G027082F04 : EV := ⟨⟨((454340040811 : Rat) / 68719476736), ((1817360163303 : Rat) / 274877906944)⟩, ⟨((4247641676015 : Rat) / 2199023255552), ((4247641676083 : Rat) / 2199023255552)⟩, ⟨((854125554609 : Rat) / 549755813888), ((427062777305 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G027082F04AtU_exact : edge q11EdgeS001G027082F04U q11EdgeS001G027082Y = q11EdgeS001G027082F04 := by
  refine q11Edge082_exact q11EdgeS001G027082F04U q11EdgeS001G027082Y q11EdgeS001G027082F04LogArgument q11EdgeS001G027082F04AtanArgument q11EdgeS001G027082F04LogValue q11EdgeS001G027082F04AtanValue q11EdgeS001G027082F04
    q11EdgeS001G027082F04LogArgument_exact q11EdgeS001G027082F04AtanArgument_exact q11EdgeS001G027082F04LogValue_exact q11EdgeS001G027082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F04U = N3.frac (2161899918935199129229) (313339100403512605000) := rfl
  have hBridge5 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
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
  have hInt17 : 0 < (313339100403512605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313339100403512604999 rfl
  have hInt18 : (0 : Int) * 313339100403512605000 ≤ (2161899918935199129229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2161899918935199129229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G027082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62667820080702521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62667820080702520 rfl
  have hInt22 : (0 : Int) * 62667820080702521 ≤ (7416473577500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7416473577500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G027082F04LogValue.lo = N3.frac (4247641676015) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G027082F04LogValue.hi = N3.frac (4247641676083) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4247641676015 : Int) * (2199023255552 : Int) = (4247641676015 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F04LogValue.lo) = N3.frac (4247641676015) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4247641676083 : Int) * (2199023255552 : Int) = (4247641676083 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F04LogValue.hi) = N3.frac (4247641676083) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G027082F04AtanValue.lo = N3.frac (854125554609) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G027082F04AtanValue.hi = N3.frac (427062777305) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4247641676015 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2048618420463 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F04LogValue.lo) - (1 : Rat)) = N3.frac (2048618420463) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2161899918935199129229 : Int) * (2048618420463 : Int) * (689039968661067285503368232960000 : Int) = (4428907997128115384973486995013027 : Int) * 313339100403512605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F04LogValue.lo) - (1 : Rat))) = N3.frac (4428907997128115384973486995013027) (689039968661067285503368232960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1076624951032917633599012864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7416473577500000 : Int) * (854125554609 : Int) * (1076624951032917633599012864 : Int) = (197956237738286932615546875 : Int) * 62667820080702521 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G027082Y * q11EdgeS001G027082F04AtanValue.lo) = N3.frac (197956237738286932615546875) (1076624951032917633599012864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1076624951032917633599012864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((4428907997128115384973486995013027 : Int) * 1076624951032917633599012864 + (197956237738286932615546875 : Int) * 689039968661067285503368232960000) * (689039968661067285503368232960000 : Int) = (4555599989280619021847436995013027 : Int) * 689039968661067285503368232960000 * 1076624951032917633599012864 := rfl
  have hBridge57 : ((q11EdgeS001G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F04AtanValue.lo)) = N3.frac (4555599989280619021847436995013027) (689039968661067285503368232960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4247641676083 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2048618420531 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F04LogValue.hi) - (1 : Rat)) = N3.frac (2048618420531) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2161899918935199129229 : Int) * (2048618420531 : Int) * (689039968661067285503368232960000 : Int) = (4428907997275124579461080535800599 : Int) * 313339100403512605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F04LogValue.hi) - (1 : Rat))) = N3.frac (4428907997275124579461080535800599) (689039968661067285503368232960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538312475516458816799506432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7416473577500000 : Int) * (427062777305 : Int) * (538312475516458816799506432 : Int) = (98978118869259348707421875 : Int) * 62667820080702521 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G027082Y * q11EdgeS001G027082F04AtanValue.hi) = N3.frac (98978118869259348707421875) (538312475516458816799506432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538312475516458816799506432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((4428907997275124579461080535800599 : Int) * 538312475516458816799506432 + (98978118869259348707421875 : Int) * 689039968661067285503368232960000) * (689039968661067285503368232960000 : Int) = (4555599989427776545806580535800599 : Int) * 689039968661067285503368232960000 * 538312475516458816799506432 := rfl
  have hBridge77 : ((q11EdgeS001G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F04AtanValue.hi)) = N3.frac (4555599989427776545806580535800599) (689039968661067285503368232960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (689039968661067285503368232960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7269440652976 : Int) * 689039968661067285503368232960000 ≤ (4555599989280619021847436995013027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190027601707370864257625806077952 rfl
  have hInt80 : (4555599989280619021847436995013027 : Int) * 1099511627776 < ((7269440652976 : Int)+1) * 689039968661067285503368232960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499012366953696421245742426882047 rfl
  have hBridge81 : (rdn ((q11EdgeS001G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F04AtanValue.lo))) = N3.frac (7269440652976) 1099511627776 := root129_rdn_cert (7269440652976 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (689039968661067285503368232960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7269440653212 : Int)-1) * 689039968661067285503368232960000 < (4555599989427776545806580535800599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67043674160193421145629811277823 rfl
  have hInt84 : (4555599989427776545806580535800599 : Int) * 1099511627776 ≤ (7269440653212 : Int) * 689039968661067285503368232960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 621996294500873864357738421682176 rfl
  have hBridge85 : (rup ((q11EdgeS001G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F04AtanValue.hi))) = N3.frac (7269440653212) 1099511627776 := root129_rup_cert (7269440653212 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G027082F04.g.lo = N3.frac (454340040811) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7269440652976 : Int) * 68719476736 = (454340040811 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F04AtanValue.lo))) = q11EdgeS001G027082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G027082F04.g.hi = N3.frac (1817360163303) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7269440653212 : Int) * 274877906944 = (1817360163303 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F04AtanValue.hi))) = q11EdgeS001G027082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G027082F04.l.lo = N3.frac (4247641676015) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4247641676015 : Int) * 2199023255552 = (4247641676015 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F04LogValue.lo) = q11EdgeS001G027082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G027082F04.l.hi = N3.frac (4247641676083) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4247641676083 : Int) * 2199023255552 = (4247641676083 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F04LogValue.hi) = q11EdgeS001G027082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G027082F04.a.lo = N3.frac (854125554609) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (854125554609 : Int) * 549755813888 = (854125554609 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G027082F04AtanValue.lo = q11EdgeS001G027082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G027082F04.a.hi = N3.frac (427062777305) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (427062777305 : Int) * 274877906944 = (427062777305 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G027082F04AtanValue.hi = q11EdgeS001G027082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G027082F04_exact : edge (q11EdgeS001G027082X + frequencyEdge 4) q11EdgeS001G027082Y = q11EdgeS001G027082F04 := by
  rw [q11EdgeS001G027082F04U_exact]
  exact q11EdgeS001G027082F04AtU_exact

end Li2Lean.P0.Q11Data
end
