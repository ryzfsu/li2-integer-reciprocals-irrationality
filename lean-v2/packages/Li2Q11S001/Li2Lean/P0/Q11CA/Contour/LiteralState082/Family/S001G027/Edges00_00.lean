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
def q11EdgeS001G027082P00U : Rat := ((673539192018514255479 : Rat) / 313339100403512605000)
def q11EdgeS001G027082P00LogArgument : Rat := ((455030145193096908564613493591941681519441 : Rat) / 98181391841682553141533422393886025000000)
def q11EdgeS001G027082P00AtanArgument : Rat := ((673539192018514255479 : Rat) / 37082367887500000000)
theorem q11EdgeS001G027082P00U_exact : q11EdgeS001G027082X - pinnedEdge 0 = q11EdgeS001G027082P00U := by
  have hBridge1 : q11EdgeS001G027082X = N3.frac (751873967119392406729) (313339100403512605000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751873967119392406729 : Int) * 32 - (8 : Int) * 313339100403512605000) * (313339100403512605000 : Int) = (673539192018514255479 : Int) * 313339100403512605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G027082X - pinnedEdge 0) = N3.frac (673539192018514255479) (313339100403512605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G027082P00U = N3.frac (673539192018514255479) (313339100403512605000) := rfl
  have hInt9 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (673539192018514255479 : Int) * 313339100403512605000 = (673539192018514255479 : Int) * 313339100403512605000 := rfl
  have hBridge12 : (q11EdgeS001G027082X - pinnedEdge 0) = q11EdgeS001G027082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G027082P00LogArgument_exact : q11EdgeS001G027082P00U ^ 2 + q11EdgeS001G027082Y ^ 2 = q11EdgeS001G027082P00LogArgument := by
  have hBridge1 : q11EdgeS001G027082P00U = N3.frac (673539192018514255479) (313339100403512605000) := rfl
  have hInt2 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (673539192018514255479 : Int) * (673539192018514255479 : Int) * (98181391841682553141533422393886025000000 : Int) = (453655043184953017351957243591941681519441 : Int) * 313339100403512605000 * 313339100403512605000 := rfl
  have hBridge6 : (q11EdgeS001G027082P00U * q11EdgeS001G027082P00U) = N3.frac (453655043184953017351957243591941681519441) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P00U ^ 2) = (q11EdgeS001G027082P00U * q11EdgeS001G027082P00U) := pow_two q11EdgeS001G027082P00U
  have hBridge8 : (q11EdgeS001G027082P00U ^ 2) = N3.frac (453655043184953017351957243591941681519441) (98181391841682553141533422393886025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((453655043184953017351957243591941681519441 : Int) * 3927255673667302125661336895755441 + (55004080325755648506250000000000 : Int) * 98181391841682553141533422393886025000000) * (98181391841682553141533422393886025000000 : Int) = (455030145193096908564613493591941681519441 : Int) * 98181391841682553141533422393886025000000 * 3927255673667302125661336895755441 := rfl
  have hBridge21 : ((q11EdgeS001G027082P00U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = N3.frac (455030145193096908564613493591941681519441) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G027082P00LogArgument = N3.frac (455030145193096908564613493591941681519441) (98181391841682553141533422393886025000000) := rfl
  have hInt23 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (455030145193096908564613493591941681519441 : Int) * 98181391841682553141533422393886025000000 = (455030145193096908564613493591941681519441 : Int) * 98181391841682553141533422393886025000000 := rfl
  have hBridge26 : ((q11EdgeS001G027082P00U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = q11EdgeS001G027082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G027082P00AtanArgument_exact : q11EdgeS001G027082P00U / q11EdgeS001G027082Y = q11EdgeS001G027082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G027082P00U = N3.frac (673539192018514255479) (313339100403512605000) := rfl
  have hBridge2 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7416473577500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (673539192018514255479 : Int) * 62667820080702521 * (37082367887500000000 : Int) = (673539192018514255479 : Int) * 313339100403512605000 * (7416473577500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G027082P00U / q11EdgeS001G027082Y) = N3.frac (673539192018514255479) (37082367887500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G027082P00AtanArgument = N3.frac (673539192018514255479) (37082367887500000000) := rfl
  have hInt10 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (673539192018514255479 : Int) * 37082367887500000000 = (673539192018514255479 : Int) * 37082367887500000000 := rfl
  have hBridge13 : (q11EdgeS001G027082P00U / q11EdgeS001G027082Y) = q11EdgeS001G027082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G027082P00LogK : Int := 2
def q11EdgeS001G027082P00LogDown : Rat := ((318486353577 : Rat) / 274877906944)
def q11EdgeS001G027082P00LogUp : Rat := ((1273945414309 : Rat) / 1099511627776)
def q11EdgeS001G027082P00LogY : Rat := ((43608446633 : Rat) / 593364260521)
theorem q11EdgeS001G027082P00LogK_exact : logRed q11EdgeS001G027082P00LogArgument = q11EdgeS001G027082P00LogK := by
  have hBridge1 : q11EdgeS001G027082P00LogArgument = N3.frac (455030145193096908564613493591941681519441) (98181391841682553141533422393886025000000) := rfl
  have hInt2 : (98181391841682553141533422393886025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (13932298715980196011826367783908034570161 : Int) * 455030145193096908564613493591941681519441 + (-64570442409583007383426770953292039035752 : Int) * 98181391841682553141533422393886025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G027082P00LogArgument.num = (455030145193096908564613493591941681519441 : Int) ∧ q11EdgeS001G027082P00LogArgument.den = (98181391841682553141533422393886025000000 : Nat) := N3.canonical hInt2 (13932298715980196011826367783908034570161) (-64570442409583007383426770953292039035752) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 455030145193096908564613493591941681519441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (455030145193096908564613493591941681519441 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 455030145193096908564613493591941681519441 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98181391841682553141533422393886025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98181391841682553141533422393886025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98181391841682553141533422393886025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (392725567366730212566133689575544100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (455030145193096908564613493591941681519441 : Int) * 1 * (392725567366730212566133689575544100000000 : Int) = (455030145193096908564613493591941681519441 : Int) * 98181391841682553141533422393886025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G027082P00LogArgument / pow2z (2 : Int)) = N3.frac (455030145193096908564613493591941681519441) (392725567366730212566133689575544100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (392725567366730212566133689575544100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392725567366730212566133689575544099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (455030145193096908564613493591941681519441 : Int) * 3 ≤ (4 : Int) * 392725567366730212566133689575544100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205811833887630124570694277526351355441677 rfl
  have hBridge42 : (q11EdgeS001G027082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (392725567366730212566133689575544100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392725567366730212566133689575544099999999 rfl
  have hInt45 : (2 : Int) * 392725567366730212566133689575544100000000 ≤ (455030145193096908564613493591941681519441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 579639300845830300561573101624736844558323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G027082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G027082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G027082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 455030145193096908564613493591941681519441 : Int) - (Nat.log2 98181391841682553141533422393886025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G027082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G027082P00LogDown_exact : rdn (q11EdgeS001G027082P00LogArgument / pow2z q11EdgeS001G027082P00LogK) = q11EdgeS001G027082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G027082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G027082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P00LogArgument = N3.frac (455030145193096908564613493591941681519441) (98181391841682553141533422393886025000000) := rfl
  have hInt10 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392725567366730212566133689575544100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (455030145193096908564613493591941681519441 : Int) * 1 * (392725567366730212566133689575544100000000 : Int) = (455030145193096908564613493591941681519441 : Int) * 98181391841682553141533422393886025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P00LogArgument / pow2z q11EdgeS001G027082P00LogK) = N3.frac (455030145193096908564613493591941681519441) (392725567366730212566133689575544100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392725567366730212566133689575544100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1273945414308 : Int) * 392725567366730212566133689575544100000000 ≤ (455030145193096908564613493591941681519441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58118551567526995536754224878168099593216 rfl
  have hInt18 : (455030145193096908564613493591941681519441 : Int) * 1099511627776 < ((1273945414308 : Int)+1) * 392725567366730212566133689575544100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 334607015799203217029379464697376000406783 rfl
  have hBridge19 : (rdn (q11EdgeS001G027082P00LogArgument / pow2z q11EdgeS001G027082P00LogK)) = N3.frac (1273945414308) 1099511627776 := root129_rdn_cert (1273945414308 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082P00LogDown = N3.frac (318486353577) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1273945414308 : Int) * 274877906944 = (318486353577 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G027082P00LogArgument / pow2z q11EdgeS001G027082P00LogK)) = q11EdgeS001G027082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082P00LogUp_exact : rup (q11EdgeS001G027082P00LogArgument / pow2z q11EdgeS001G027082P00LogK) = q11EdgeS001G027082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G027082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G027082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P00LogArgument = N3.frac (455030145193096908564613493591941681519441) (98181391841682553141533422393886025000000) := rfl
  have hInt10 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392725567366730212566133689575544100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (455030145193096908564613493591941681519441 : Int) * 1 * (392725567366730212566133689575544100000000 : Int) = (455030145193096908564613493591941681519441 : Int) * 98181391841682553141533422393886025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P00LogArgument / pow2z q11EdgeS001G027082P00LogK) = N3.frac (455030145193096908564613493591941681519441) (392725567366730212566133689575544100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392725567366730212566133689575544100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1273945414309 : Int)-1) * 392725567366730212566133689575544100000000 < (455030145193096908564613493591941681519441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58118551567526995536754224878168099593215 rfl
  have hInt18 : (455030145193096908564613493591941681519441 : Int) * 1099511627776 ≤ (1273945414309 : Int) * 392725567366730212566133689575544100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 334607015799203217029379464697376000406784 rfl
  have hBridge19 : (rup (q11EdgeS001G027082P00LogArgument / pow2z q11EdgeS001G027082P00LogK)) = N3.frac (1273945414309) 1099511627776 := root129_rup_cert (1273945414309 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082P00LogUp = N3.frac (1273945414309) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1273945414309 : Int) * 1099511627776 = (1273945414309 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G027082P00LogArgument / pow2z q11EdgeS001G027082P00LogK)) = q11EdgeS001G027082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082P00LogY_exact : logCoordinate q11EdgeS001G027082P00LogDown = q11EdgeS001G027082P00LogY := by
  have hBridge1 : q11EdgeS001G027082P00LogDown = N3.frac (318486353577) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((318486353577 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (43608446633 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G027082P00LogDown - (1 : Rat)) = N3.frac (43608446633) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((318486353577 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (593364260521 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G027082P00LogDown + (1 : Rat)) = N3.frac (593364260521) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43608446633 : Int) * 274877906944 * (593364260521 : Int) = (43608446633 : Int) * 274877906944 * (593364260521 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G027082P00LogDown - (1 : Rat)) / (q11EdgeS001G027082P00LogDown + (1 : Rat))) = N3.frac (43608446633) (593364260521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G027082P00LogDown = ((q11EdgeS001G027082P00LogDown - (1 : Rat)) / (q11EdgeS001G027082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G027082P00LogDown = N3.frac (43608446633) (593364260521) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G027082P00LogY = N3.frac (43608446633) (593364260521) := rfl
  have hInt23 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43608446633 : Int) * 593364260521 = (43608446633 : Int) * 593364260521 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G027082P00LogDown = q11EdgeS001G027082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G027082P00LogH0 : Rat := ((18780227002951298295487837384659470679840986583631448246127852785387034648765400563104623686751339667510809915267467855148 : Rat) / 18746365603244651565231465442423283370707540162299238357076190751640627878439588609171463272415651876051513680929915541465)
def q11EdgeS001G027082P00LogH1 : Rat := ((17805889430897185176537545898222097558681544926915752828310732688766582307609983745765251914563747 : Rat) / 53244446157177407363138523233948256443442777004616124092589809275922824112157260014100525416145865)
def q11EdgeS001G027082P00LogH2 : Rat := ((30362735727306354698937123139847391844173940734347516461576339419482290528 : Rat) / 151227768975863917053020723064933736678370831141215309798670212375508654265)
def q11EdgeS001G027082P00LogH3 : Rat := ((12323935483740200315825542572682773323107078174415 : Rat) / 85905065260348814081855908766243613249075145941333)
def q11EdgeS001G027082P00LogH4 : Rat := ((3890007871859653632436052 : Rat) / 34856033420699682759952659)
def q11EdgeS001G027082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082P00LogP1 : Rat := ((1901696617743209036689 : Rat) / 352081145663633159191441)
def q11EdgeS001G027082P00LogP2 : Rat := ((3616450025935960911142960034442191348082721 : Rat) / 123961133131816470536588612938302472220887656481)
def q11EdgeS001G027082P00LogP3 : Rat := ((6877390782559757463374579275239036821877387255121626361495950769 : Rat) / 43644377770812097273599054275594151999529821397176135584031807323379121)
def q11EdgeS001G027082P00LogP4 : Rat := ((13078710790092212346879984017452487452823727278459405837546018446264242125002658763841 : Rat) / 15366362527323927088928866734184200993778579222111435524556943513974841013609598849668261303361)
def q11EdgeS001G027082P00LogP5 : Rat := ((24871740073959973385545759334808969183576408626416850736637581533594185134341919187671711967335053155562449 : Rat) / 5410206523302929744655545582228941809728005818845379035231223882147367353085018357625241925661082792511259359575733201)
def q11EdgeS001G027082P00LogP6 : Rat := ((47298503976037913161849396659117928829416911658629451332723144071231250731346947866028864566300463547466841885783210383271691361 : Rat) / 1904831711001357133290547846619316739357097643490207910010084427846237764639194376982167939774538948195003097156662802367303871977349898732641)
theorem q11EdgeS001G027082P00LogH6_exact : hsum (q11EdgeS001G027082P00LogY ^ 2) 6 0 = q11EdgeS001G027082P00LogH6 := by
  have hBridge1 : q11EdgeS001G027082P00LogY = N3.frac (43608446633) (593364260521) := rfl
  have hInt2 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43608446633 : Int) * (43608446633 : Int) * (352081145663633159191441 : Int) = (1901696617743209036689 : Int) * 593364260521 * 593364260521 := rfl
  have hBridge6 : (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) = N3.frac (1901696617743209036689) (352081145663633159191441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P00LogY ^ 2) = (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) := pow_two q11EdgeS001G027082P00LogY
  have hBridge8 : (q11EdgeS001G027082P00LogY ^ 2) = N3.frac (1901696617743209036689) (352081145663633159191441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G027082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G027082P00LogH5_exact : hsum (q11EdgeS001G027082P00LogY ^ 2) 5 1 = q11EdgeS001G027082P00LogH5 := by
  have hBridge1 : q11EdgeS001G027082P00LogY = N3.frac (43608446633) (593364260521) := rfl
  have hInt2 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43608446633 : Int) * (43608446633 : Int) * (352081145663633159191441 : Int) = (1901696617743209036689 : Int) * 593364260521 * 593364260521 := rfl
  have hBridge6 : (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) = N3.frac (1901696617743209036689) (352081145663633159191441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P00LogY ^ 2) = (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) := pow_two q11EdgeS001G027082P00LogY
  have hBridge8 : (q11EdgeS001G027082P00LogY ^ 2) = N3.frac (1901696617743209036689) (352081145663633159191441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1901696617743209036689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 352081145663633159191441 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G027082P00LogY ^ 2) * q11EdgeS001G027082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082P00LogY ^ 2) * q11EdgeS001G027082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082P00LogY ^ 2) * q11EdgeS001G027082P00LogH6)) = q11EdgeS001G027082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P00LogY ^ 2) 5 0 q11EdgeS001G027082P00LogH6 q11EdgeS001G027082P00LogH5 q11EdgeS001G027082P00LogH6_exact hBridge32
theorem q11EdgeS001G027082P00LogH4_exact : hsum (q11EdgeS001G027082P00LogY ^ 2) 4 2 = q11EdgeS001G027082P00LogH4 := by
  have hBridge1 : q11EdgeS001G027082P00LogY = N3.frac (43608446633) (593364260521) := rfl
  have hInt2 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43608446633 : Int) * (43608446633 : Int) * (352081145663633159191441 : Int) = (1901696617743209036689 : Int) * 593364260521 * 593364260521 := rfl
  have hBridge6 : (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) = N3.frac (1901696617743209036689) (352081145663633159191441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P00LogY ^ 2) = (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) := pow_two q11EdgeS001G027082P00LogY
  have hBridge8 : (q11EdgeS001G027082P00LogY ^ 2) = N3.frac (1901696617743209036689) (352081145663633159191441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P00LogH4 = N3.frac (3890007871859653632436052) (34856033420699682759952659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3872892602299964751105851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1901696617743209036689 : Int) * (1 : Int) * (3872892602299964751105851 : Int) = (1901696617743209036689 : Int) * 352081145663633159191441 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G027082P00LogY ^ 2) * q11EdgeS001G027082P00LogH5) = N3.frac (1901696617743209036689) (3872892602299964751105851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3872892602299964751105851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34856033420699682759952659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3872892602299964751105851 + (1901696617743209036689 : Int) * 9) * (34856033420699682759952659 : Int) = (3890007871859653632436052 : Int) * 9 * 3872892602299964751105851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082P00LogY ^ 2) * q11EdgeS001G027082P00LogH5)) = N3.frac (3890007871859653632436052) (34856033420699682759952659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34856033420699682759952659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34856033420699682759952659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3890007871859653632436052 : Int) * 34856033420699682759952659 = (3890007871859653632436052 : Int) * 34856033420699682759952659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082P00LogY ^ 2) * q11EdgeS001G027082P00LogH5)) = q11EdgeS001G027082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P00LogY ^ 2) 4 1 q11EdgeS001G027082P00LogH5 q11EdgeS001G027082P00LogH4 q11EdgeS001G027082P00LogH5_exact hBridge32
theorem q11EdgeS001G027082P00LogH3_exact : hsum (q11EdgeS001G027082P00LogY ^ 2) 3 3 = q11EdgeS001G027082P00LogH3 := by
  have hBridge1 : q11EdgeS001G027082P00LogY = N3.frac (43608446633) (593364260521) := rfl
  have hInt2 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43608446633 : Int) * (43608446633 : Int) * (352081145663633159191441 : Int) = (1901696617743209036689 : Int) * 593364260521 * 593364260521 := rfl
  have hBridge6 : (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) = N3.frac (1901696617743209036689) (352081145663633159191441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P00LogY ^ 2) = (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) := pow_two q11EdgeS001G027082P00LogY
  have hBridge8 : (q11EdgeS001G027082P00LogY ^ 2) = N3.frac (1901696617743209036689) (352081145663633159191441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P00LogH3 = N3.frac (12323935483740200315825542572682773323107078174415) (85905065260348814081855908766243613249075145941333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P00LogH4 = N3.frac (3890007871859653632436052) (34856033420699682759952659) := rfl
  have hInt19 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34856033420699682759952659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12272152180049830583122272680891944749867877991619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1901696617743209036689 : Int) * (3890007871859653632436052 : Int) * (12272152180049830583122272680891944749867877991619 : Int) = (7397614812909961814752841684404081891314311828 : Int) * 352081145663633159191441 * 34856033420699682759952659 := rfl
  have hBridge23 : ((q11EdgeS001G027082P00LogY ^ 2) * q11EdgeS001G027082P00LogH4) = N3.frac (7397614812909961814752841684404081891314311828) (12272152180049830583122272680891944749867877991619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12272152180049830583122272680891944749867877991619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85905065260348814081855908766243613249075145941333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12272152180049830583122272680891944749867877991619 + (7397614812909961814752841684404081891314311828 : Int) * 7) * (85905065260348814081855908766243613249075145941333 : Int) = (12323935483740200315825542572682773323107078174415 : Int) * 7 * 12272152180049830583122272680891944749867877991619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082P00LogY ^ 2) * q11EdgeS001G027082P00LogH4)) = N3.frac (12323935483740200315825542572682773323107078174415) (85905065260348814081855908766243613249075145941333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85905065260348814081855908766243613249075145941333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85905065260348814081855908766243613249075145941333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12323935483740200315825542572682773323107078174415 : Int) * 85905065260348814081855908766243613249075145941333 = (12323935483740200315825542572682773323107078174415 : Int) * 85905065260348814081855908766243613249075145941333 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082P00LogY ^ 2) * q11EdgeS001G027082P00LogH4)) = q11EdgeS001G027082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P00LogY ^ 2) 3 2 q11EdgeS001G027082P00LogH4 q11EdgeS001G027082P00LogH3 q11EdgeS001G027082P00LogH4_exact hBridge32
theorem q11EdgeS001G027082P00LogH2_exact : hsum (q11EdgeS001G027082P00LogY ^ 2) 2 4 = q11EdgeS001G027082P00LogH2 := by
  have hBridge1 : q11EdgeS001G027082P00LogY = N3.frac (43608446633) (593364260521) := rfl
  have hInt2 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43608446633 : Int) * (43608446633 : Int) * (352081145663633159191441 : Int) = (1901696617743209036689 : Int) * 593364260521 * 593364260521 := rfl
  have hBridge6 : (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) = N3.frac (1901696617743209036689) (352081145663633159191441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P00LogY ^ 2) = (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) := pow_two q11EdgeS001G027082P00LogY
  have hBridge8 : (q11EdgeS001G027082P00LogY ^ 2) = N3.frac (1901696617743209036689) (352081145663633159191441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P00LogH2 = N3.frac (30362735727306354698937123139847391844173940734347516461576339419482290528) (151227768975863917053020723064933736678370831141215309798670212375508654265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P00LogH3 = N3.frac (12323935483740200315825542572682773323107078174415) (85905065260348814081855908766243613249075145941333) := rfl
  have hInt19 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85905065260348814081855908766243613249075145941333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30245553795172783410604144612986747335674166228243061959734042475101730853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1901696617743209036689 : Int) * (12323935483740200315825542572682773323107078174415 : Int) * (30245553795172783410604144612986747335674166228243061959734042475101730853 : Int) = (23436386426714257666595705372128901699954901220890900368459388876111935 : Int) * 352081145663633159191441 * 85905065260348814081855908766243613249075145941333 := rfl
  have hBridge23 : ((q11EdgeS001G027082P00LogY ^ 2) * q11EdgeS001G027082P00LogH3) = N3.frac (23436386426714257666595705372128901699954901220890900368459388876111935) (30245553795172783410604144612986747335674166228243061959734042475101730853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30245553795172783410604144612986747335674166228243061959734042475101730853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (151227768975863917053020723064933736678370831141215309798670212375508654265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30245553795172783410604144612986747335674166228243061959734042475101730853 + (23436386426714257666595705372128901699954901220890900368459388876111935 : Int) * 5) * (151227768975863917053020723064933736678370831141215309798670212375508654265 : Int) = (30362735727306354698937123139847391844173940734347516461576339419482290528 : Int) * 5 * 30245553795172783410604144612986747335674166228243061959734042475101730853 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082P00LogY ^ 2) * q11EdgeS001G027082P00LogH3)) = N3.frac (30362735727306354698937123139847391844173940734347516461576339419482290528) (151227768975863917053020723064933736678370831141215309798670212375508654265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (151227768975863917053020723064933736678370831141215309798670212375508654265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (151227768975863917053020723064933736678370831141215309798670212375508654265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30362735727306354698937123139847391844173940734347516461576339419482290528 : Int) * 151227768975863917053020723064933736678370831141215309798670212375508654265 = (30362735727306354698937123139847391844173940734347516461576339419482290528 : Int) * 151227768975863917053020723064933736678370831141215309798670212375508654265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082P00LogY ^ 2) * q11EdgeS001G027082P00LogH3)) = q11EdgeS001G027082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P00LogY ^ 2) 2 3 q11EdgeS001G027082P00LogH3 q11EdgeS001G027082P00LogH2 q11EdgeS001G027082P00LogH3_exact hBridge32
theorem q11EdgeS001G027082P00LogH1_exact : hsum (q11EdgeS001G027082P00LogY ^ 2) 1 5 = q11EdgeS001G027082P00LogH1 := by
  have hBridge1 : q11EdgeS001G027082P00LogY = N3.frac (43608446633) (593364260521) := rfl
  have hInt2 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43608446633 : Int) * (43608446633 : Int) * (352081145663633159191441 : Int) = (1901696617743209036689 : Int) * 593364260521 * 593364260521 := rfl
  have hBridge6 : (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) = N3.frac (1901696617743209036689) (352081145663633159191441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P00LogY ^ 2) = (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) := pow_two q11EdgeS001G027082P00LogY
  have hBridge8 : (q11EdgeS001G027082P00LogY ^ 2) = N3.frac (1901696617743209036689) (352081145663633159191441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P00LogH1 = N3.frac (17805889430897185176537545898222097558681544926915752828310732688766582307609983745765251914563747) (53244446157177407363138523233948256443442777004616124092589809275922824112157260014100525416145865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P00LogH2 = N3.frac (30362735727306354698937123139847391844173940734347516461576339419482290528) (151227768975863917053020723064933736678370831141215309798670212375508654265) := rfl
  have hInt19 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (151227768975863917053020723064933736678370831141215309798670212375508654265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53244446157177407363138523233948256443442777004616124092589809275922824112157260014100525416145865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1901696617743209036689 : Int) * (30362735727306354698937123139847391844173940734347516461576339419482290528 : Int) * (53244446157177407363138523233948256443442777004616124092589809275922824112157260014100525416145865 : Int) = (57740711838049388824704820239345410867285925377044797447462930125640936890897074398410109181792 : Int) * 352081145663633159191441 * 151227768975863917053020723064933736678370831141215309798670212375508654265 := rfl
  have hBridge23 : ((q11EdgeS001G027082P00LogY ^ 2) * q11EdgeS001G027082P00LogH2) = N3.frac (57740711838049388824704820239345410867285925377044797447462930125640936890897074398410109181792) (53244446157177407363138523233948256443442777004616124092589809275922824112157260014100525416145865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53244446157177407363138523233948256443442777004616124092589809275922824112157260014100525416145865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53244446157177407363138523233948256443442777004616124092589809275922824112157260014100525416145865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53244446157177407363138523233948256443442777004616124092589809275922824112157260014100525416145865 + (57740711838049388824704820239345410867285925377044797447462930125640936890897074398410109181792 : Int) * 3) * (53244446157177407363138523233948256443442777004616124092589809275922824112157260014100525416145865 : Int) = (17805889430897185176537545898222097558681544926915752828310732688766582307609983745765251914563747 : Int) * 3 * 53244446157177407363138523233948256443442777004616124092589809275922824112157260014100525416145865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082P00LogY ^ 2) * q11EdgeS001G027082P00LogH2)) = N3.frac (17805889430897185176537545898222097558681544926915752828310732688766582307609983745765251914563747) (53244446157177407363138523233948256443442777004616124092589809275922824112157260014100525416145865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53244446157177407363138523233948256443442777004616124092589809275922824112157260014100525416145865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53244446157177407363138523233948256443442777004616124092589809275922824112157260014100525416145865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17805889430897185176537545898222097558681544926915752828310732688766582307609983745765251914563747 : Int) * 53244446157177407363138523233948256443442777004616124092589809275922824112157260014100525416145865 = (17805889430897185176537545898222097558681544926915752828310732688766582307609983745765251914563747 : Int) * 53244446157177407363138523233948256443442777004616124092589809275922824112157260014100525416145865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082P00LogY ^ 2) * q11EdgeS001G027082P00LogH2)) = q11EdgeS001G027082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P00LogY ^ 2) 1 4 q11EdgeS001G027082P00LogH2 q11EdgeS001G027082P00LogH1 q11EdgeS001G027082P00LogH2_exact hBridge32
theorem q11EdgeS001G027082P00LogH0_exact : hsum (q11EdgeS001G027082P00LogY ^ 2) 0 6 = q11EdgeS001G027082P00LogH0 := by
  have hBridge1 : q11EdgeS001G027082P00LogY = N3.frac (43608446633) (593364260521) := rfl
  have hInt2 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43608446633 : Int) * (43608446633 : Int) * (352081145663633159191441 : Int) = (1901696617743209036689 : Int) * 593364260521 * 593364260521 := rfl
  have hBridge6 : (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) = N3.frac (1901696617743209036689) (352081145663633159191441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P00LogY ^ 2) = (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) := pow_two q11EdgeS001G027082P00LogY
  have hBridge8 : (q11EdgeS001G027082P00LogY ^ 2) = N3.frac (1901696617743209036689) (352081145663633159191441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P00LogH0 = N3.frac (18780227002951298295487837384659470679840986583631448246127852785387034648765400563104623686751339667510809915267467855148) (18746365603244651565231465442423283370707540162299238357076190751640627878439588609171463272415651876051513680929915541465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P00LogH1 = N3.frac (17805889430897185176537545898222097558681544926915752828310732688766582307609983745765251914563747) (53244446157177407363138523233948256443442777004616124092589809275922824112157260014100525416145865) := rfl
  have hInt19 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53244446157177407363138523233948256443442777004616124092589809275922824112157260014100525416145865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18746365603244651565231465442423283370707540162299238357076190751640627878439588609171463272415651876051513680929915541465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1901696617743209036689 : Int) * (17805889430897185176537545898222097558681544926915752828310732688766582307609983745765251914563747 : Int) * (18746365603244651565231465442423283370707540162299238357076190751640627878439588609171463272415651876051513680929915541465 : Int) = (33861399706646730256371942236187309133446421332209889051662033746406770325811953933160414335687791459296234337552313683 : Int) * 352081145663633159191441 * 53244446157177407363138523233948256443442777004616124092589809275922824112157260014100525416145865 := rfl
  have hBridge23 : ((q11EdgeS001G027082P00LogY ^ 2) * q11EdgeS001G027082P00LogH1) = N3.frac (33861399706646730256371942236187309133446421332209889051662033746406770325811953933160414335687791459296234337552313683) (18746365603244651565231465442423283370707540162299238357076190751640627878439588609171463272415651876051513680929915541465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18746365603244651565231465442423283370707540162299238357076190751640627878439588609171463272415651876051513680929915541465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18746365603244651565231465442423283370707540162299238357076190751640627878439588609171463272415651876051513680929915541465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18746365603244651565231465442423283370707540162299238357076190751640627878439588609171463272415651876051513680929915541465 + (33861399706646730256371942236187309133446421332209889051662033746406770325811953933160414335687791459296234337552313683 : Int) * 1) * (18746365603244651565231465442423283370707540162299238357076190751640627878439588609171463272415651876051513680929915541465 : Int) = (18780227002951298295487837384659470679840986583631448246127852785387034648765400563104623686751339667510809915267467855148 : Int) * 1 * 18746365603244651565231465442423283370707540162299238357076190751640627878439588609171463272415651876051513680929915541465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082P00LogY ^ 2) * q11EdgeS001G027082P00LogH1)) = N3.frac (18780227002951298295487837384659470679840986583631448246127852785387034648765400563104623686751339667510809915267467855148) (18746365603244651565231465442423283370707540162299238357076190751640627878439588609171463272415651876051513680929915541465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18746365603244651565231465442423283370707540162299238357076190751640627878439588609171463272415651876051513680929915541465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18746365603244651565231465442423283370707540162299238357076190751640627878439588609171463272415651876051513680929915541465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18780227002951298295487837384659470679840986583631448246127852785387034648765400563104623686751339667510809915267467855148 : Int) * 18746365603244651565231465442423283370707540162299238357076190751640627878439588609171463272415651876051513680929915541465 = (18780227002951298295487837384659470679840986583631448246127852785387034648765400563104623686751339667510809915267467855148 : Int) * 18746365603244651565231465442423283370707540162299238357076190751640627878439588609171463272415651876051513680929915541465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082P00LogY ^ 2) * q11EdgeS001G027082P00LogH1)) = q11EdgeS001G027082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P00LogY ^ 2) 0 5 q11EdgeS001G027082P00LogH1 q11EdgeS001G027082P00LogH0 q11EdgeS001G027082P00LogH1_exact hBridge32
theorem q11EdgeS001G027082P00LogP0_exact : (q11EdgeS001G027082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G027082P00LogP0 := by
  have hBridge1 : q11EdgeS001G027082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G027082P00LogP1_exact : (q11EdgeS001G027082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G027082P00LogP1 := by
  have hBridge1 : q11EdgeS001G027082P00LogP1 = N3.frac (1901696617743209036689) (352081145663633159191441) := rfl
  have hBridge2 : q11EdgeS001G027082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082P00LogY = N3.frac (43608446633) (593364260521) := rfl
  have hInt4 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43608446633 : Int) * (43608446633 : Int) * (352081145663633159191441 : Int) = (1901696617743209036689 : Int) * 593364260521 * 593364260521 := rfl
  have hBridge8 : (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) = N3.frac (1901696617743209036689) (352081145663633159191441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P00LogY ^ 2) = (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) := pow_two q11EdgeS001G027082P00LogY
  have hBridge10 : (q11EdgeS001G027082P00LogY ^ 2) = N3.frac (1901696617743209036689) (352081145663633159191441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1901696617743209036689 : Int) * (352081145663633159191441 : Int) = (1901696617743209036689 : Int) * 1 * 352081145663633159191441 := rfl
  have hBridge15 : (q11EdgeS001G027082P00LogP0 * (q11EdgeS001G027082P00LogY ^ 2)) = N3.frac (1901696617743209036689) (352081145663633159191441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1901696617743209036689 : Int) * 352081145663633159191441 = (1901696617743209036689 : Int) * 352081145663633159191441 := rfl
  have hBridge19 : (q11EdgeS001G027082P00LogP0 * (q11EdgeS001G027082P00LogY ^ 2)) = q11EdgeS001G027082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P00LogY ^ 2) 0 q11EdgeS001G027082P00LogP0 q11EdgeS001G027082P00LogP1 q11EdgeS001G027082P00LogP0_exact hBridge19
theorem q11EdgeS001G027082P00LogP2_exact : (q11EdgeS001G027082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G027082P00LogP2 := by
  have hBridge1 : q11EdgeS001G027082P00LogP2 = N3.frac (3616450025935960911142960034442191348082721) (123961133131816470536588612938302472220887656481) := rfl
  have hBridge2 : q11EdgeS001G027082P00LogP1 = N3.frac (1901696617743209036689) (352081145663633159191441) := rfl
  have hBridge3 : q11EdgeS001G027082P00LogY = N3.frac (43608446633) (593364260521) := rfl
  have hInt4 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43608446633 : Int) * (43608446633 : Int) * (352081145663633159191441 : Int) = (1901696617743209036689 : Int) * 593364260521 * 593364260521 := rfl
  have hBridge8 : (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) = N3.frac (1901696617743209036689) (352081145663633159191441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P00LogY ^ 2) = (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) := pow_two q11EdgeS001G027082P00LogY
  have hBridge10 : (q11EdgeS001G027082P00LogY ^ 2) = N3.frac (1901696617743209036689) (352081145663633159191441) := hBridge9.trans hBridge8
  have hInt11 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123961133131816470536588612938302472220887656481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1901696617743209036689 : Int) * (1901696617743209036689 : Int) * (123961133131816470536588612938302472220887656481 : Int) = (3616450025935960911142960034442191348082721 : Int) * 352081145663633159191441 * 352081145663633159191441 := rfl
  have hBridge15 : (q11EdgeS001G027082P00LogP1 * (q11EdgeS001G027082P00LogY ^ 2)) = N3.frac (3616450025935960911142960034442191348082721) (123961133131816470536588612938302472220887656481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123961133131816470536588612938302472220887656481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123961133131816470536588612938302472220887656481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3616450025935960911142960034442191348082721 : Int) * 123961133131816470536588612938302472220887656481 = (3616450025935960911142960034442191348082721 : Int) * 123961133131816470536588612938302472220887656481 := rfl
  have hBridge19 : (q11EdgeS001G027082P00LogP1 * (q11EdgeS001G027082P00LogY ^ 2)) = q11EdgeS001G027082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P00LogY ^ 2) 1 q11EdgeS001G027082P00LogP1 q11EdgeS001G027082P00LogP2 q11EdgeS001G027082P00LogP1_exact hBridge19
theorem q11EdgeS001G027082P00LogP3_exact : (q11EdgeS001G027082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G027082P00LogP3 := by
  have hBridge1 : q11EdgeS001G027082P00LogP3 = N3.frac (6877390782559757463374579275239036821877387255121626361495950769) (43644377770812097273599054275594151999529821397176135584031807323379121) := rfl
  have hBridge2 : q11EdgeS001G027082P00LogP2 = N3.frac (3616450025935960911142960034442191348082721) (123961133131816470536588612938302472220887656481) := rfl
  have hBridge3 : q11EdgeS001G027082P00LogY = N3.frac (43608446633) (593364260521) := rfl
  have hInt4 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43608446633 : Int) * (43608446633 : Int) * (352081145663633159191441 : Int) = (1901696617743209036689 : Int) * 593364260521 * 593364260521 := rfl
  have hBridge8 : (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) = N3.frac (1901696617743209036689) (352081145663633159191441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P00LogY ^ 2) = (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) := pow_two q11EdgeS001G027082P00LogY
  have hBridge10 : (q11EdgeS001G027082P00LogY ^ 2) = N3.frac (1901696617743209036689) (352081145663633159191441) := hBridge9.trans hBridge8
  have hInt11 : (123961133131816470536588612938302472220887656481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43644377770812097273599054275594151999529821397176135584031807323379121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3616450025935960911142960034442191348082721 : Int) * (1901696617743209036689 : Int) * (43644377770812097273599054275594151999529821397176135584031807323379121 : Int) = (6877390782559757463374579275239036821877387255121626361495950769 : Int) * 123961133131816470536588612938302472220887656481 * 352081145663633159191441 := rfl
  have hBridge15 : (q11EdgeS001G027082P00LogP2 * (q11EdgeS001G027082P00LogY ^ 2)) = N3.frac (6877390782559757463374579275239036821877387255121626361495950769) (43644377770812097273599054275594151999529821397176135584031807323379121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43644377770812097273599054275594151999529821397176135584031807323379121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43644377770812097273599054275594151999529821397176135584031807323379121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6877390782559757463374579275239036821877387255121626361495950769 : Int) * 43644377770812097273599054275594151999529821397176135584031807323379121 = (6877390782559757463374579275239036821877387255121626361495950769 : Int) * 43644377770812097273599054275594151999529821397176135584031807323379121 := rfl
  have hBridge19 : (q11EdgeS001G027082P00LogP2 * (q11EdgeS001G027082P00LogY ^ 2)) = q11EdgeS001G027082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P00LogY ^ 2) 2 q11EdgeS001G027082P00LogP2 q11EdgeS001G027082P00LogP3 q11EdgeS001G027082P00LogP2_exact hBridge19
theorem q11EdgeS001G027082P00LogP4_exact : (q11EdgeS001G027082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G027082P00LogP4 := by
  have hBridge1 : q11EdgeS001G027082P00LogP4 = N3.frac (13078710790092212346879984017452487452823727278459405837546018446264242125002658763841) (15366362527323927088928866734184200993778579222111435524556943513974841013609598849668261303361) := rfl
  have hBridge2 : q11EdgeS001G027082P00LogP3 = N3.frac (6877390782559757463374579275239036821877387255121626361495950769) (43644377770812097273599054275594151999529821397176135584031807323379121) := rfl
  have hBridge3 : q11EdgeS001G027082P00LogY = N3.frac (43608446633) (593364260521) := rfl
  have hInt4 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43608446633 : Int) * (43608446633 : Int) * (352081145663633159191441 : Int) = (1901696617743209036689 : Int) * 593364260521 * 593364260521 := rfl
  have hBridge8 : (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) = N3.frac (1901696617743209036689) (352081145663633159191441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P00LogY ^ 2) = (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) := pow_two q11EdgeS001G027082P00LogY
  have hBridge10 : (q11EdgeS001G027082P00LogY ^ 2) = N3.frac (1901696617743209036689) (352081145663633159191441) := hBridge9.trans hBridge8
  have hInt11 : (43644377770812097273599054275594151999529821397176135584031807323379121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15366362527323927088928866734184200993778579222111435524556943513974841013609598849668261303361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6877390782559757463374579275239036821877387255121626361495950769 : Int) * (1901696617743209036689 : Int) * (15366362527323927088928866734184200993778579222111435524556943513974841013609598849668261303361 : Int) = (13078710790092212346879984017452487452823727278459405837546018446264242125002658763841 : Int) * 43644377770812097273599054275594151999529821397176135584031807323379121 * 352081145663633159191441 := rfl
  have hBridge15 : (q11EdgeS001G027082P00LogP3 * (q11EdgeS001G027082P00LogY ^ 2)) = N3.frac (13078710790092212346879984017452487452823727278459405837546018446264242125002658763841) (15366362527323927088928866734184200993778579222111435524556943513974841013609598849668261303361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15366362527323927088928866734184200993778579222111435524556943513974841013609598849668261303361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15366362527323927088928866734184200993778579222111435524556943513974841013609598849668261303361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13078710790092212346879984017452487452823727278459405837546018446264242125002658763841 : Int) * 15366362527323927088928866734184200993778579222111435524556943513974841013609598849668261303361 = (13078710790092212346879984017452487452823727278459405837546018446264242125002658763841 : Int) * 15366362527323927088928866734184200993778579222111435524556943513974841013609598849668261303361 := rfl
  have hBridge19 : (q11EdgeS001G027082P00LogP3 * (q11EdgeS001G027082P00LogY ^ 2)) = q11EdgeS001G027082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P00LogY ^ 2) 3 q11EdgeS001G027082P00LogP3 q11EdgeS001G027082P00LogP4 q11EdgeS001G027082P00LogP3_exact hBridge19
theorem q11EdgeS001G027082P00LogP5_exact : (q11EdgeS001G027082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G027082P00LogP5 := by
  have hBridge1 : q11EdgeS001G027082P00LogP5 = N3.frac (24871740073959973385545759334808969183576408626416850736637581533594185134341919187671711967335053155562449) (5410206523302929744655545582228941809728005818845379035231223882147367353085018357625241925661082792511259359575733201) := rfl
  have hBridge2 : q11EdgeS001G027082P00LogP4 = N3.frac (13078710790092212346879984017452487452823727278459405837546018446264242125002658763841) (15366362527323927088928866734184200993778579222111435524556943513974841013609598849668261303361) := rfl
  have hBridge3 : q11EdgeS001G027082P00LogY = N3.frac (43608446633) (593364260521) := rfl
  have hInt4 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43608446633 : Int) * (43608446633 : Int) * (352081145663633159191441 : Int) = (1901696617743209036689 : Int) * 593364260521 * 593364260521 := rfl
  have hBridge8 : (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) = N3.frac (1901696617743209036689) (352081145663633159191441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P00LogY ^ 2) = (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) := pow_two q11EdgeS001G027082P00LogY
  have hBridge10 : (q11EdgeS001G027082P00LogY ^ 2) = N3.frac (1901696617743209036689) (352081145663633159191441) := hBridge9.trans hBridge8
  have hInt11 : (15366362527323927088928866734184200993778579222111435524556943513974841013609598849668261303361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5410206523302929744655545582228941809728005818845379035231223882147367353085018357625241925661082792511259359575733201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13078710790092212346879984017452487452823727278459405837546018446264242125002658763841 : Int) * (1901696617743209036689 : Int) * (5410206523302929744655545582228941809728005818845379035231223882147367353085018357625241925661082792511259359575733201 : Int) = (24871740073959973385545759334808969183576408626416850736637581533594185134341919187671711967335053155562449 : Int) * 15366362527323927088928866734184200993778579222111435524556943513974841013609598849668261303361 * 352081145663633159191441 := rfl
  have hBridge15 : (q11EdgeS001G027082P00LogP4 * (q11EdgeS001G027082P00LogY ^ 2)) = N3.frac (24871740073959973385545759334808969183576408626416850736637581533594185134341919187671711967335053155562449) (5410206523302929744655545582228941809728005818845379035231223882147367353085018357625241925661082792511259359575733201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5410206523302929744655545582228941809728005818845379035231223882147367353085018357625241925661082792511259359575733201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5410206523302929744655545582228941809728005818845379035231223882147367353085018357625241925661082792511259359575733201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24871740073959973385545759334808969183576408626416850736637581533594185134341919187671711967335053155562449 : Int) * 5410206523302929744655545582228941809728005818845379035231223882147367353085018357625241925661082792511259359575733201 = (24871740073959973385545759334808969183576408626416850736637581533594185134341919187671711967335053155562449 : Int) * 5410206523302929744655545582228941809728005818845379035231223882147367353085018357625241925661082792511259359575733201 := rfl
  have hBridge19 : (q11EdgeS001G027082P00LogP4 * (q11EdgeS001G027082P00LogY ^ 2)) = q11EdgeS001G027082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P00LogY ^ 2) 4 q11EdgeS001G027082P00LogP4 q11EdgeS001G027082P00LogP5 q11EdgeS001G027082P00LogP4_exact hBridge19
theorem q11EdgeS001G027082P00LogP6_exact : (q11EdgeS001G027082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G027082P00LogP6 := by
  have hBridge1 : q11EdgeS001G027082P00LogP6 = N3.frac (47298503976037913161849396659117928829416911658629451332723144071231250731346947866028864566300463547466841885783210383271691361) (1904831711001357133290547846619316739357097643490207910010084427846237764639194376982167939774538948195003097156662802367303871977349898732641) := rfl
  have hBridge2 : q11EdgeS001G027082P00LogP5 = N3.frac (24871740073959973385545759334808969183576408626416850736637581533594185134341919187671711967335053155562449) (5410206523302929744655545582228941809728005818845379035231223882147367353085018357625241925661082792511259359575733201) := rfl
  have hBridge3 : q11EdgeS001G027082P00LogY = N3.frac (43608446633) (593364260521) := rfl
  have hInt4 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43608446633 : Int) * (43608446633 : Int) * (352081145663633159191441 : Int) = (1901696617743209036689 : Int) * 593364260521 * 593364260521 := rfl
  have hBridge8 : (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) = N3.frac (1901696617743209036689) (352081145663633159191441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P00LogY ^ 2) = (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) := pow_two q11EdgeS001G027082P00LogY
  have hBridge10 : (q11EdgeS001G027082P00LogY ^ 2) = N3.frac (1901696617743209036689) (352081145663633159191441) := hBridge9.trans hBridge8
  have hInt11 : (5410206523302929744655545582228941809728005818845379035231223882147367353085018357625241925661082792511259359575733201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1904831711001357133290547846619316739357097643490207910010084427846237764639194376982167939774538948195003097156662802367303871977349898732641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24871740073959973385545759334808969183576408626416850736637581533594185134341919187671711967335053155562449 : Int) * (1901696617743209036689 : Int) * (1904831711001357133290547846619316739357097643490207910010084427846237764639194376982167939774538948195003097156662802367303871977349898732641 : Int) = (47298503976037913161849396659117928829416911658629451332723144071231250731346947866028864566300463547466841885783210383271691361 : Int) * 5410206523302929744655545582228941809728005818845379035231223882147367353085018357625241925661082792511259359575733201 * 352081145663633159191441 := rfl
  have hBridge15 : (q11EdgeS001G027082P00LogP5 * (q11EdgeS001G027082P00LogY ^ 2)) = N3.frac (47298503976037913161849396659117928829416911658629451332723144071231250731346947866028864566300463547466841885783210383271691361) (1904831711001357133290547846619316739357097643490207910010084427846237764639194376982167939774538948195003097156662802367303871977349898732641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1904831711001357133290547846619316739357097643490207910010084427846237764639194376982167939774538948195003097156662802367303871977349898732641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1904831711001357133290547846619316739357097643490207910010084427846237764639194376982167939774538948195003097156662802367303871977349898732641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47298503976037913161849396659117928829416911658629451332723144071231250731346947866028864566300463547466841885783210383271691361 : Int) * 1904831711001357133290547846619316739357097643490207910010084427846237764639194376982167939774538948195003097156662802367303871977349898732641 = (47298503976037913161849396659117928829416911658629451332723144071231250731346947866028864566300463547466841885783210383271691361 : Int) * 1904831711001357133290547846619316739357097643490207910010084427846237764639194376982167939774538948195003097156662802367303871977349898732641 := rfl
  have hBridge19 : (q11EdgeS001G027082P00LogP5 * (q11EdgeS001G027082P00LogY ^ 2)) = q11EdgeS001G027082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P00LogY ^ 2) 5 q11EdgeS001G027082P00LogP5 q11EdgeS001G027082P00LogP6 q11EdgeS001G027082P00LogP5_exact hBridge19
def q11EdgeS001G027082P00LogPositive : QI := ⟨((1686152719725 : Rat) / 1099511627776), ((1686152719727 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G027082P00LogPositive_exact : logPos q11EdgeS001G027082P00LogArgument q11EdgeS001G027082P00LogK = q11EdgeS001G027082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G027082P00LogArgument q11EdgeS001G027082P00LogK q11EdgeS001G027082P00LogDown q11EdgeS001G027082P00LogUp q11EdgeS001G027082P00LogY q11EdgeS001G027082P00LogH0 q11EdgeS001G027082P00LogP6 q11EdgeS001G027082P00LogPositive
    q11EdgeS001G027082P00LogDown_exact q11EdgeS001G027082P00LogUp_exact q11EdgeS001G027082P00LogY_exact q11EdgeS001G027082P00LogH0_exact q11EdgeS001G027082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P00LogDown = N3.frac (318486353577) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G027082P00LogUp = N3.frac (1273945414309) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G027082P00LogY = N3.frac (43608446633) (593364260521) := rfl
  have hBridge7 : q11EdgeS001G027082P00LogH0 = N3.frac (18780227002951298295487837384659470679840986583631448246127852785387034648765400563104623686751339667510809915267467855148) (18746365603244651565231465442423283370707540162299238357076190751640627878439588609171463272415651876051513680929915541465) := rfl
  have hBridge8 : q11EdgeS001G027082P00LogP6 = N3.frac (47298503976037913161849396659117928829416911658629451332723144071231250731346947866028864566300463547466841885783210383271691361) (1904831711001357133290547846619316739357097643490207910010084427846237764639194376982167939774538948195003097156662802367303871977349898732641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (318486353577 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318486353576 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G027082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (593364260521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 593364260520 rfl
  have hInt15 : (0 : Int) * 593364260521 ≤ (43608446633 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43608446633 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G027082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18746365603244651565231465442423283370707540162299238357076190751640627878439588609171463272415651876051513680929915541465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11123423363625572754251873686444657639532715880961595890868032873002780328630443574452480183132424052779472764587694074888365038003265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43608446633 : Int) * (18780227002951298295487837384659470679840986583631448246127852785387034648765400563104623686751339667510809915267467855148 : Int) * (11123423363625572754251873686444657639532715880961595890868032873002780328630443574452480183132424052779472764587694074888365038003265 : Int) = (818976527013827225216845221289504820019873892358361002181767917086430902730807869793016130839243505031901118140548623882264532316684 : Int) * 593364260521 * 18746365603244651565231465442423283370707540162299238357076190751640627878439588609171463272415651876051513680929915541465 := rfl
  have hBridge21 : (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogH0) = N3.frac (818976527013827225216845221289504820019873892358361002181767917086430902730807869793016130839243505031901118140548623882264532316684) (11123423363625572754251873686444657639532715880961595890868032873002780328630443574452480183132424052779472764587694074888365038003265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (11123423363625572754251873686444657639532715880961595890868032873002780328630443574452480183132424052779472764587694074888365038003265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11123423363625572754251873686444657639532715880961595890868032873002780328630443574452480183132424052779472764587694074888365038003265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (818976527013827225216845221289504820019873892358361002181767917086430902730807869793016130839243505031901118140548623882264532316684 : Int) * (11123423363625572754251873686444657639532715880961595890868032873002780328630443574452480183132424052779472764587694074888365038003265 : Int) = (1637953054027654450433690442579009640039747784716722004363535834172861805461615739586032261678487010063802236281097247764529064633368 : Int) * 1 * 11123423363625572754251873686444657639532715880961595890868032873002780328630443574452480183132424052779472764587694074888365038003265 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogH0)) = N3.frac (1637953054027654450433690442579009640039747784716722004363535834172861805461615739586032261678487010063802236281097247764529064633368) (11123423363625572754251873686444657639532715880961595890868032873002780328630443574452480183132424052779472764587694074888365038003265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1904831711001357133290547846619316739357097643490207910010084427846237764639194376982167939774538948195003097156662802367303871977349898732641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1130259059615271455822374354448239806842901140182358906027678660181760251907079613871205383187753366459441140451667941414822830224340276722767762050365961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43608446633 : Int) * (47298503976037913161849396659117928829416911658629451332723144071231250731346947866028864566300463547466841885783210383271691361 : Int) * (1130259059615271455822374354448239806842901140182358906027678660181760251907079613871205383187753366459441140451667941414822830224340276722767762050365961 : Int) = (2062614286459787646903197705792392692211119552573017942365127954794258348119785596223152974077098454852869636713226211406315028655815637513 : Int) * 593364260521 * 1904831711001357133290547846619316739357097643490207910010084427846237764639194376982167939774538948195003097156662802367303871977349898732641 := rfl
  have hBridge31 : (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogP6) = N3.frac (2062614286459787646903197705792392692211119552573017942365127954794258348119785596223152974077098454852869636713226211406315028655815637513) (1130259059615271455822374354448239806842901140182358906027678660181760251907079613871205383187753366459441140451667941414822830224340276722767762050365961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (593364260521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (43608446633 : Int) * (43608446633 : Int) * (352081145663633159191441 : Int) = (1901696617743209036689 : Int) * 593364260521 * 593364260521 := rfl
  have hBridge36 : (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) = N3.frac (1901696617743209036689) (352081145663633159191441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G027082P00LogY ^ 2) = (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogY) := pow_two q11EdgeS001G027082P00LogY
  have hBridge38 : (q11EdgeS001G027082P00LogY ^ 2) = N3.frac (1901696617743209036689) (352081145663633159191441) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 352081145663633159191441 - (1901696617743209036689 : Int) * 1) * (352081145663633159191441 : Int) = (350179449045889950154752 : Int) * 1 * 352081145663633159191441 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G027082P00LogY ^ 2)) = N3.frac (350179449045889950154752) (352081145663633159191441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1130259059615271455822374354448239806842901140182358906027678660181760251907079613871205383187753366459441140451667941414822830224340276722767762050365961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (352081145663633159191441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1124154189027008096132847012848067644140967976403647692178739485871488878323783958970309054181355078167466287929229921077631291918108386307020836088840192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (350179449045889950154752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2062614286459787646903197705792392692211119552573017942365127954794258348119785596223152974077098454852869636713226211406315028655815637513 : Int) * 352081145663633159191441 * (1124154189027008096132847012848067644140967976403647692178739485871488878323783958970309054181355078167466287929229921077631291918108386307020836088840192 : Int) = (2062614286459787646903197705792392692211119552573017942365127954794258348119785596223152974077098454852869636713226211406315028655815637513 : Int) * 1130259059615271455822374354448239806842901140182358906027678660181760251907079613871205383187753366459441140451667941414822830224340276722767762050365961 * (350179449045889950154752 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogP6) / ((1 : Rat) - (q11EdgeS001G027082P00LogY ^ 2))) = N3.frac (2062614286459787646903197705792392692211119552573017942365127954794258348119785596223152974077098454852869636713226211406315028655815637513) (1124154189027008096132847012848067644140967976403647692178739485871488878323783958970309054181355078167466287929229921077631291918108386307020836088840192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1124154189027008096132847012848067644140967976403647692178739485871488878323783958970309054181355078167466287929229921077631291918108386307020836088840192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (562077094513504048066423506424033822070483988201823846089369742935744439161891979485154527090677539083733143964614960538815645959054193153510418044420096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2062614286459787646903197705792392692211119552573017942365127954794258348119785596223152974077098454852869636713226211406315028655815637513 : Int) * (562077094513504048066423506424033822070483988201823846089369742935744439161891979485154527090677539083733143964614960538815645959054193153510418044420096 : Int) = (2062614286459787646903197705792392692211119552573017942365127954794258348119785596223152974077098454852869636713226211406315028655815637513 : Int) * 1 * 1124154189027008096132847012848067644140967976403647692178739485871488878323783958970309054181355078167466287929229921077631291918108386307020836088840192 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogP6) / ((1 : Rat) - (q11EdgeS001G027082P00LogY ^ 2)))) = N3.frac (2062614286459787646903197705792392692211119552573017942365127954794258348119785596223152974077098454852869636713226211406315028655815637513) (562077094513504048066423506424033822070483988201823846089369742935744439161891979485154527090677539083733143964614960538815645959054193153510418044420096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G027082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G027082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G027082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G027082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1273945414309 : Int) * 274877906944 - (318486353577 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS001G027082P00LogUp - q11EdgeS001G027082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1273945414308 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (318486353577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1273945414308 : Int) = (1 : Int) * 1099511627776 * (318486353577 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G027082P00LogUp - q11EdgeS001G027082P00LogDown) / q11EdgeS001G027082P00LogDown) = N3.frac (1) (1273945414308) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (11123423363625572754251873686444657639532715880961595890868032873002780328630443574452480183132424052779472764587694074888365038003265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (562077094513504048066423506424033822070483988201823846089369742935744439161891979485154527090677539083733143964614960538815645959054193153510418044420096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (92742720594728167930959878559965580641629858053300934604746007584397832461712176615050496969961793948815968754161468488904581583243941870329218977329315840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1637953054027654450433690442579009640039747784716722004363535834172861805461615739586032261678487010063802236281097247764529064633368 : Int) * 562077094513504048066423506424033822070483988201823846089369742935744439161891979485154527090677539083733143964614960538815645959054193153510418044420096 - (2062614286459787646903197705792392692211119552573017942365127954794258348119785596223152974077098454852869636713226211406315028655815637513 : Int) * 11123423363625572754251873686444657639532715880961595890868032873002780328630443574452480183132424052779472764587694074888365038003265) * (92742720594728167930959878559965580641629858053300934604746007584397832461712176615050496969961793948815968754161468488904581583243941870329218977329315840 : Int) = (13656607095771965626271791339406138328420218163586767456771224505064098388705568646358899492957775476355231361436593242029478791766127603016948639508928563 : Int) * 11123423363625572754251873686444657639532715880961595890868032873002780328630443574452480183132424052779472764587694074888365038003265 * 562077094513504048066423506424033822070483988201823846089369742935744439161891979485154527090677539083733143964614960538815645959054193153510418044420096 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogP6) / ((1 : Rat) - (q11EdgeS001G027082P00LogY ^ 2))))) = N3.frac (13656607095771965626271791339406138328420218163586767456771224505064098388705568646358899492957775476355231361436593242029478791766127603016948639508928563) (92742720594728167930959878559965580641629858053300934604746007584397832461712176615050496969961793948815968754161468488904581583243941870329218977329315840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G027082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (92742720594728167930959878559965580641629858053300934604746007584397832461712176615050496969961793948815968754161468488904581583243941870329218977329315840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (8844635066483322899909961563107069076693521313982099018549538381995948072596757565980004975315265078431698680320879792108972700428384959252282998784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((13656607095771965626271791339406138328420218163586767456771224505064098388705568646358899492957775476355231361436593242029478791766127603016948639508928563 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 92742720594728167930959878559965580641629858053300934604746007584397832461712176615050496969961793948815968754161468488904581583243941870329218977329315840) * (8844635066483322899909961563107069076693521313982099018549538381995948072596757565980004975315265078431698680320879792108972700428384959252282998784000000000000000000000 : Int) = (13563663262477986652495691764410503039758893439576475620245190264012490191811010466568221820662966183941907201570813685149642732388936753660115604146007480476750043169731 : Int) * 92742720594728167930959878559965580641629858053300934604746007584397832461712176615050496969961793948815968754161468488904581583243941870329218977329315840 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogP6) / ((1 : Rat) - (q11EdgeS001G027082P00LogY ^ 2))))) + ((q11EdgeS001G027082P00LogK : Rat) * L2.lo)) = N3.frac (13563663262477986652495691764410503039758893439576475620245190264012490191811010466568221820662966183941907201570813685149642732388936753660115604146007480476750043169731) (8844635066483322899909961563107069076693521313982099018549538381995948072596757565980004975315265078431698680320879792108972700428384959252282998784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (11123423363625572754251873686444657639532715880961595890868032873002780328630443574452480183132424052779472764587694074888365038003265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (562077094513504048066423506424033822070483988201823846089369742935744439161891979485154527090677539083733143964614960538815645959054193153510418044420096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (92742720594728167930959878559965580641629858053300934604746007584397832461712176615050496969961793948815968754161468488904581583243941870329218977329315840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1637953054027654450433690442579009640039747784716722004363535834172861805461615739586032261678487010063802236281097247764529064633368 : Int) * 562077094513504048066423506424033822070483988201823846089369742935744439161891979485154527090677539083733143964614960538815645959054193153510418044420096 + (2062614286459787646903197705792392692211119552573017942365127954794258348119785596223152974077098454852869636713226211406315028655815637513 : Int) * 11123423363625572754251873686444657639532715880961595890868032873002780328630443574452480183132424052779472764587694074888365038003265) * (92742720594728167930959878559965580641629858053300934604746007584397832461712176615050496969961793948815968754161468488904581583243941870329218977329315840 : Int) = (13656607095772646288986323069329616383663129653175197126223573600985078880930650751613779022204529116836676803926694689009594156415891686976405058669307853 : Int) * 11123423363625572754251873686444657639532715880961595890868032873002780328630443574452480183132424052779472764587694074888365038003265 * 562077094513504048066423506424033822070483988201823846089369742935744439161891979485154527090677539083733143964614960538815645959054193153510418044420096 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogP6) / ((1 : Rat) - (q11EdgeS001G027082P00LogY ^ 2))))) = N3.frac (13656607095772646288986323069329616383663129653175197126223573600985078880930650751613779022204529116836676803926694689009594156415891686976405058669307853) (92742720594728167930959878559965580641629858053300934604746007584397832461712176615050496969961793948815968754161468488904581583243941870329218977329315840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (92742720594728167930959878559965580641629858053300934604746007584397832461712176615050496969961793948815968754161468488904581583243941870329218977329315840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1273945414308 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (92742720594728167930959878559965580641629858053300934604746007584397832461712176615050496969961793948815968754161468488904581583243941870329218977329315840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((13656607095772646288986323069329616383663129653175197126223573600985078880930650751613779022204529116836676803926694689009594156415891686976405058669307853 : Int) * 1273945414308 + (1 : Int) * 92742720594728167930959878559965580641629858053300934604746007584397832461712176615050496969961793948815968754161468488904581583243941870329218977329315840) * (92742720594728167930959878559965580641629858053300934604746007584397832461712176615050496969961793948815968754161468488904581583243941870329218977329315840 : Int) = (13656607095845445892135022727948710391175514815957230758880015328045263545679450542590601708105095583111178673860243814227158884759813214883656594389264333 : Int) * 92742720594728167930959878559965580641629858053300934604746007584397832461712176615050496969961793948815968754161468488904581583243941870329218977329315840 * 1273945414308 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogP6) / ((1 : Rat) - (q11EdgeS001G027082P00LogY ^ 2))))) + ((q11EdgeS001G027082P00LogUp - q11EdgeS001G027082P00LogDown) / q11EdgeS001G027082P00LogDown)) = N3.frac (13656607095845445892135022727948710391175514815957230758880015328045263545679450542590601708105095583111178673860243814227158884759813214883656594389264333) (92742720594728167930959878559965580641629858053300934604746007584397832461712176615050496969961793948815968754161468488904581583243941870329218977329315840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G027082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (92742720594728167930959878559965580641629858053300934604746007584397832461712176615050496969961793948815968754161468488904581583243941870329218977329315840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (8844635066483322899909961563107069076693521313982099018549538381995948072596757565980004975315265078431698680320879792108972700428384959252282998784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((13656607095845445892135022727948710391175514815957230758880015328045263545679450542590601708105095583111178673860243814227158884759813214883656594389264333 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 92742720594728167930959878559965580641629858053300934604746007584397832461712176615050496969961793948815968754161468488904581583243941870329218977329315840) * (8844635066483322899909961563107069076693521313982099018549538381995948072596757565980004975315265078431698680320879792108972700428384959252282998784000000000000000000000 : Int) = (13563663262484994276745027704745970225601142013784772821725297622857987993227729322559632827597203135768579594069170901040080052192366218843804446733175568792776581823549 : Int) * 92742720594728167930959878559965580641629858053300934604746007584397832461712176615050496969961793948815968754161468488904581583243941870329218977329315840 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogP6) / ((1 : Rat) - (q11EdgeS001G027082P00LogY ^ 2))))) + ((q11EdgeS001G027082P00LogUp - q11EdgeS001G027082P00LogDown) / q11EdgeS001G027082P00LogDown)) + ((q11EdgeS001G027082P00LogK : Rat) * L2.hi)) = N3.frac (13563663262484994276745027704745970225601142013784772821725297622857987993227729322559632827597203135768579594069170901040080052192366218843804446733175568792776581823549) (8844635066483322899909961563107069076693521313982099018549538381995948072596757565980004975315265078431698680320879792108972700428384959252282998784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (8844635066483322899909961563107069076693521313982099018549538381995948072596757565980004975315265078431698680320879792108972700428384959252282998784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1686152719725 : Int) * 8844635066483322899909961563107069076693521313982099018549538381995948072596757565980004975315265078431698680320879792108972700428384959252282998784000000000000000000000 ≤ (13563663262477986652495691764410503039758893439576475620245190264012490191811010466568221820662966183941907201570813685149642732388936753660115604146007480476750043169731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6740748614183657460952957276071398463086279161410999973456467454464070362142278494114599079485251946317501922363926430709235518226552947893871416063980487829202462048256 rfl
  have hInt114 : (13563663262477986652495691764410503039758893439576475620245190264012490191811010466568221820662966183941907201570813685149642732388936753660115604146007480476750043169731 : Int) * 1099511627776 < ((1686152719725 : Int)+1) * 8844635066483322899909961563107069076693521313982099018549538381995948072596757565980004975315265078431698680320879792108972700428384959252282998784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2103886452299665438957004287035670613607242152571099045093070927531877710454479071865405895830013132114196757956953361399737182201832011358411582720019512170797537951743 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogP6) / ((1 : Rat) - (q11EdgeS001G027082P00LogY ^ 2))))) + ((q11EdgeS001G027082P00LogK : Rat) * L2.lo))) = N3.frac (1686152719725) 1099511627776 := root129_rdn_cert (1686152719725 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (8844635066483322899909961563107069076693521313982099018549538381995948072596757565980004975315265078431698680320879792108972700428384959252282998784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1686152719727 : Int)-1) * 8844635066483322899909961563107069076693521313982099018549538381995948072596757565980004975315265078431698680320879792108972700428384959252282998784000000000000000000000 < (13563663262484994276745027704745970225601142013784772821725297622857987993227729322559632827597203135768579594069170901040080052192366218843804446733175568792776581823549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5601077892930264406352136723808960766172744332007179562356368797193870541614367437440688391603045757234917091653237408167674429117006145948204371756446711503615399297023 rfl
  have hInt118 : (13563663262484994276745027704745970225601142013784772821725297622857987993227729322559632827597203135768579594069170901040080052192366218843804446733175568792776581823549 : Int) * 1099511627776 ≤ (1686152719727 : Int) * 8844635066483322899909961563107069076693521313982099018549538381995948072596757565980004975315265078431698680320879792108972700428384959252282998784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3243557173553058493557824839298108310520776981974919456193169584802077530982390128539316583712219321196781588667642383941298271311378813304078627027553288496384600702976 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogP6) / ((1 : Rat) - (q11EdgeS001G027082P00LogY ^ 2))))) + ((q11EdgeS001G027082P00LogUp - q11EdgeS001G027082P00LogDown) / q11EdgeS001G027082P00LogDown)) + ((q11EdgeS001G027082P00LogK : Rat) * L2.hi))) = N3.frac (1686152719727) 1099511627776 := root129_rup_cert (1686152719727 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G027082P00LogPositive.lo = N3.frac (1686152719725) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G027082P00LogPositive.hi = N3.frac (1686152719727) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1686152719725 : Int) * 1099511627776 = (1686152719725 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogP6) / ((1 : Rat) - (q11EdgeS001G027082P00LogY ^ 2))))) + ((q11EdgeS001G027082P00LogK : Rat) * L2.lo))) = q11EdgeS001G027082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1686152719727 : Int) * 1099511627776 = (1686152719727 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G027082P00LogY * q11EdgeS001G027082P00LogP6) / ((1 : Rat) - (q11EdgeS001G027082P00LogY ^ 2))))) + ((q11EdgeS001G027082P00LogUp - q11EdgeS001G027082P00LogDown) / q11EdgeS001G027082P00LogDown)) + ((q11EdgeS001G027082P00LogK : Rat) * L2.hi))) = q11EdgeS001G027082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G027082P00LogValue : QI := ⟨((1686152719725 : Rat) / 1099511627776), ((1686152719727 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G027082P00LogValue_exact : logI q11EdgeS001G027082P00LogArgument = q11EdgeS001G027082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G027082P00LogArgument q11EdgeS001G027082P00LogK q11EdgeS001G027082P00LogPositive q11EdgeS001G027082P00LogValue q11EdgeS001G027082P00LogK_exact q11EdgeS001G027082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P00LogArgument = N3.frac (455030145193096908564613493591941681519441) (98181391841682553141533422393886025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98181391841682553141533422393886025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98181391841682553141533422393886024999999 rfl
  have hInt7 : (0 : Int) * 98181391841682553141533422393886025000000 < (455030145193096908564613493591941681519441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 455030145193096908564613493591941681519440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G027082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082P00LogPositive.lo = N3.frac (1686152719725) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G027082P00LogPositive.hi = N3.frac (1686152719727) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G027082P00LogValue.lo = N3.frac (1686152719725) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G027082P00LogValue.hi = N3.frac (1686152719727) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1686152719725 : Int) * 1099511627776 = (1686152719725 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G027082P00LogPositive.lo = q11EdgeS001G027082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1686152719727 : Int) * 1099511627776 = (1686152719727 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G027082P00LogPositive.hi = q11EdgeS001G027082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G027082P00AtanMagnitude : Rat := ((673539192018514255479 : Rat) / 37082367887500000000)
def q11EdgeS001G027082P00AtanReduced : Rat := ((37082367887500000000 : Rat) / 673539192018514255479)
def q11EdgeS001G027082P00AtanRatio : Rat := ((37082367887500000000 : Rat) / 673539192018514255479)
def q11EdgeS001G027082P00AtanDown : Rat := ((60534702599 : Rat) / 1099511627776)
def q11EdgeS001G027082P00AtanUp : Rat := ((7566837825 : Rat) / 137438953472)
def q11EdgeS001G027082P00AtanIndex : Nat := 0
theorem q11EdgeS001G027082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G027082P00AtanArgument = q11EdgeS001G027082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G027082P00AtanArgument = N3.frac (673539192018514255479) (37082367887500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt5 : (0 : Int) * 37082367887500000000 ≤ (673539192018514255479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673539192018514255479 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G027082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G027082P00AtanMagnitude = N3.frac (673539192018514255479) (37082367887500000000) := rfl
  have hInt8 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (673539192018514255479 : Int) * 37082367887500000000 = (673539192018514255479 : Int) * 37082367887500000000 := rfl
  have hBridge11 : q11EdgeS001G027082P00AtanArgument = q11EdgeS001G027082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G027082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G027082P00AtanMagnitude = q11EdgeS001G027082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G027082P00AtanMagnitude = N3.frac (673539192018514255479) (37082367887500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt5 : (1 : Int) * 37082367887500000000 < (673539192018514255479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 636456824131014255478 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G027082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (673539192018514255479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (673539192018514255479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 37082367887500000000 * (673539192018514255479 : Int) = (37082367887500000000 : Int) * 1 * (673539192018514255479 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G027082P00AtanMagnitude) = N3.frac (37082367887500000000) (673539192018514255479) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G027082P00AtanReduced = N3.frac (37082367887500000000) (673539192018514255479) := rfl
  have hInt14 : (673539192018514255479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (673539192018514255479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (37082367887500000000 : Int) * 673539192018514255479 = (37082367887500000000 : Int) * 673539192018514255479 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G027082P00AtanMagnitude) = q11EdgeS001G027082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G027082P00AtanIndex_exact : atIdx q11EdgeS001G027082P00AtanReduced = q11EdgeS001G027082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G027082P00AtanReduced = N3.frac (37082367887500000000) (673539192018514255479) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (673539192018514255479 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 673539192018514255478 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (37082367887500000000 : Int) * 8 < (1 : Int) * 673539192018514255479 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376880248918514255478 rfl
  have hBridge13 : q11EdgeS001G027082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G027082P00AtanIndex]
theorem q11EdgeS001G027082P00AtanRatio_exact : (q11EdgeS001G027082P00AtanReduced - (q11EdgeS001G027082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G027082P00AtanReduced * ((q11EdgeS001G027082P00AtanIndex : Rat) / 4)) = q11EdgeS001G027082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G027082P00AtanReduced = N3.frac (37082367887500000000) (673539192018514255479) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G027082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G027082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G027082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G027082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (673539192018514255479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (673539192018514255479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((37082367887500000000 : Int) * 1 - (0 : Int) * 673539192018514255479) * (673539192018514255479 : Int) = (37082367887500000000 : Int) * 673539192018514255479 * 1 := rfl
  have hBridge16 : (q11EdgeS001G027082P00AtanReduced - ((q11EdgeS001G027082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (37082367887500000000) (673539192018514255479) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (673539192018514255479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37082367887500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 673539192018514255479 * 1 := rfl
  have hBridge22 : (q11EdgeS001G027082P00AtanReduced * ((q11EdgeS001G027082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G027082P00AtanReduced * ((q11EdgeS001G027082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (673539192018514255479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (673539192018514255479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (37082367887500000000 : Int) * 1 * (673539192018514255479 : Int) = (37082367887500000000 : Int) * 673539192018514255479 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082P00AtanReduced - ((q11EdgeS001G027082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082P00AtanReduced * ((q11EdgeS001G027082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (37082367887500000000) (673539192018514255479) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G027082P00AtanRatio = N3.frac (37082367887500000000) (673539192018514255479) := rfl
  have hInt35 : (673539192018514255479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (673539192018514255479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (37082367887500000000 : Int) * 673539192018514255479 = (37082367887500000000 : Int) * 673539192018514255479 := rfl
  have hBridge38 : ((q11EdgeS001G027082P00AtanReduced - ((q11EdgeS001G027082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082P00AtanReduced * ((q11EdgeS001G027082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G027082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G027082P00AtanDown_exact : rdn q11EdgeS001G027082P00AtanRatio = q11EdgeS001G027082P00AtanDown := by
  have hBridge1 : q11EdgeS001G027082P00AtanRatio = N3.frac (37082367887500000000) (673539192018514255479) := rfl
  have hInt2 : 0 < (673539192018514255479 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (60534702599 : Int) * 673539192018514255479 ≤ (37082367887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162080485936828710079 rfl
  have hInt4 : (37082367887500000000 : Int) * 1099511627776 < ((60534702599 : Int)+1) * 673539192018514255479 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 511458706081685545399 rfl
  have hBridge5 : (rdn q11EdgeS001G027082P00AtanRatio) = N3.frac (60534702599) 1099511627776 := root129_rdn_cert (60534702599 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082P00AtanDown = N3.frac (60534702599) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60534702599 : Int) * 1099511627776 = (60534702599 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G027082P00AtanRatio) = q11EdgeS001G027082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G027082P00AtanUp_exact : rup q11EdgeS001G027082P00AtanRatio = q11EdgeS001G027082P00AtanUp := by
  have hBridge1 : q11EdgeS001G027082P00AtanRatio = N3.frac (37082367887500000000) (673539192018514255479) := rfl
  have hInt2 : 0 < (673539192018514255479 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((60534702600 : Int)-1) * 673539192018514255479 < (37082367887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162080485936828710078 rfl
  have hInt4 : (37082367887500000000 : Int) * 1099511627776 ≤ (60534702600 : Int) * 673539192018514255479 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 511458706081685545400 rfl
  have hBridge5 : (rup q11EdgeS001G027082P00AtanRatio) = N3.frac (60534702600) 1099511627776 := root129_rup_cert (60534702600 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082P00AtanUp = N3.frac (7566837825) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60534702600 : Int) * 137438953472 = (7566837825 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G027082P00AtanRatio) = q11EdgeS001G027082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G027082P00AtanH0 : Rat := ((1276924542414114612656823043976541414347127664852103286841826704411433561317362123174603826770170612117518070302681297487779 : Rat) / (495 * 2 ^ 400))
def q11EdgeS001G027082P00AtanH1 : Rat := ((351798267666222002312287532699524780195281650795743159323549710916591089600105710373694454529986541 : Rat) / (495 * 2 ^ 320))
def q11EdgeS001G027082P00AtanH2 : Rat := ((174540032623623687862220388122048028644062065807161637386423350584233063299 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G027082P00AtanH3 : Rat := ((144348394338791275460332964652419500094418697754335 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G027082P00AtanH4 : Rat := ((13265203963792176525574727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G027082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082P00AtanP1 : Rat := ((3664450218749377354801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G027082P00AtanP2 : Rat := ((13428195405692359546891142013124543837749601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G027082P00AtanP3 : Rat := ((49206953591798750935408308027488696452285390699965578925973184401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G027082P00AtanP4 : Rat := ((180316431853457392597822392173854205985631519891045297481655652817695024939079975659201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G027082P00AtanP5 : Rat := ((660760588149509137088300529858076240904313236926953005993968648722408108326000173598579276485897511637174001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G027082P00AtanP6 : Rat := ((2421324281785435995700446906545753724272003051552718482530203759188589537779901507563483948472999545869198100919435785728349728801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G027082P00AtanH6_exact : hsum (-q11EdgeS001G027082P00AtanDown ^ 2) 6 0 = q11EdgeS001G027082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G027082P00AtanDown = N3.frac (60534702599) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60534702599 : Int) * (60534702599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3664450218749377354801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanDown) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P00AtanDown ^ 2) = (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanDown) := pow_two q11EdgeS001G027082P00AtanDown
  have hBridge8 : (q11EdgeS001G027082P00AtanDown ^ 2) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P00AtanDown ^ 2)) = N3.frac (-3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G027082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G027082P00AtanH5_exact : hsum (-q11EdgeS001G027082P00AtanDown ^ 2) 5 1 = q11EdgeS001G027082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G027082P00AtanDown = N3.frac (60534702599) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60534702599 : Int) * (60534702599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3664450218749377354801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanDown) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P00AtanDown ^ 2) = (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanDown) := pow_two q11EdgeS001G027082P00AtanDown
  have hBridge8 : (q11EdgeS001G027082P00AtanDown ^ 2) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P00AtanDown ^ 2)) = N3.frac (-3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3664450218749377354801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P00AtanDown ^ 2)) * q11EdgeS001G027082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082P00AtanDown ^ 2)) * q11EdgeS001G027082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082P00AtanDown ^ 2)) * q11EdgeS001G027082P00AtanH6)) = q11EdgeS001G027082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P00AtanDown ^ 2) 5 0 q11EdgeS001G027082P00AtanH6 q11EdgeS001G027082P00AtanH5 q11EdgeS001G027082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8935505475017e7f : q11EdgeS001G027082P00AtanH4 = N3.frac (13265203963792176525574727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G027082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P00AtanH4_exact : hsum (-q11EdgeS001G027082P00AtanDown ^ 2) 4 2 = q11EdgeS001G027082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G027082P00AtanDown = N3.frac (60534702599) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60534702599 : Int) * (60534702599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3664450218749377354801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanDown) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P00AtanDown ^ 2) = (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanDown) := pow_two q11EdgeS001G027082P00AtanDown
  have hBridge8 : (q11EdgeS001G027082P00AtanDown ^ 2) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P00AtanDown ^ 2)) = N3.frac (-3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P00AtanH4 = N3.frac (13265203963792176525574727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8935505475017e7f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3664450218749377354801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3664450218749377354801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P00AtanDown ^ 2)) * q11EdgeS001G027082P00AtanH5) = N3.frac (-3664450218749377354801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3664450218749377354801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13265203963792176525574727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082P00AtanDown ^ 2)) * q11EdgeS001G027082P00AtanH5)) = N3.frac (13265203963792176525574727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13265203963792176525574727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13265203963792176525574727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082P00AtanDown ^ 2)) * q11EdgeS001G027082P00AtanH5)) = q11EdgeS001G027082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P00AtanDown ^ 2) 4 1 q11EdgeS001G027082P00AtanH5 q11EdgeS001G027082P00AtanH4 q11EdgeS001G027082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8c2b7c57798d4e81 : q11EdgeS001G027082P00AtanH3 = N3.frac (144348394338791275460332964652419500094418697754335) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G027082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P00AtanH3_exact : hsum (-q11EdgeS001G027082P00AtanDown ^ 2) 3 3 = q11EdgeS001G027082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G027082P00AtanDown = N3.frac (60534702599) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60534702599 : Int) * (60534702599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3664450218749377354801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanDown) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P00AtanDown ^ 2) = (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanDown) := pow_two q11EdgeS001G027082P00AtanDown
  have hBridge8 : (q11EdgeS001G027082P00AtanDown ^ 2) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P00AtanDown ^ 2)) = N3.frac (-3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P00AtanH3 = N3.frac (144348394338791275460332964652419500094418697754335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c2b7c57798d4e81
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P00AtanH4 = N3.frac (13265203963792176525574727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8935505475017e7f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3664450218749377354801 : Int) * (13265203963792176525574727 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-48609679566873348833119112356074121645517714327 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P00AtanDown ^ 2)) * q11EdgeS001G027082P00AtanH4) = N3.frac (-48609679566873348833119112356074121645517714327) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-48609679566873348833119112356074121645517714327 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144348394338791275460332964652419500094418697754335 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082P00AtanDown ^ 2)) * q11EdgeS001G027082P00AtanH4)) = N3.frac (144348394338791275460332964652419500094418697754335) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144348394338791275460332964652419500094418697754335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144348394338791275460332964652419500094418697754335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082P00AtanDown ^ 2)) * q11EdgeS001G027082P00AtanH4)) = q11EdgeS001G027082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P00AtanDown ^ 2) 3 2 q11EdgeS001G027082P00AtanH4 q11EdgeS001G027082P00AtanH3 q11EdgeS001G027082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_79c869f8a0adcc35 : q11EdgeS001G027082P00AtanH2 = N3.frac (174540032623623687862220388122048028644062065807161637386423350584233063299) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G027082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P00AtanH2_exact : hsum (-q11EdgeS001G027082P00AtanDown ^ 2) 2 4 = q11EdgeS001G027082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G027082P00AtanDown = N3.frac (60534702599) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60534702599 : Int) * (60534702599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3664450218749377354801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanDown) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P00AtanDown ^ 2) = (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanDown) := pow_two q11EdgeS001G027082P00AtanDown
  have hBridge8 : (q11EdgeS001G027082P00AtanDown ^ 2) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P00AtanDown ^ 2)) = N3.frac (-3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P00AtanH2 = N3.frac (174540032623623687862220388122048028644062065807161637386423350584233063299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_79c869f8a0adcc35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P00AtanH3 = N3.frac (144348394338791275460332964652419500094418697754335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c2b7c57798d4e81
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3664450218749377354801 : Int) * (144348394338791275460332964652419500094418697754335 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-75565357887272153305212890300180884571767996704927893523132668747258905 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P00AtanDown ^ 2)) * q11EdgeS001G027082P00AtanH3) = N3.frac (-75565357887272153305212890300180884571767996704927893523132668747258905) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-75565357887272153305212890300180884571767996704927893523132668747258905 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174540032623623687862220388122048028644062065807161637386423350584233063299 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082P00AtanDown ^ 2)) * q11EdgeS001G027082P00AtanH3)) = N3.frac (174540032623623687862220388122048028644062065807161637386423350584233063299) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174540032623623687862220388122048028644062065807161637386423350584233063299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174540032623623687862220388122048028644062065807161637386423350584233063299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082P00AtanDown ^ 2)) * q11EdgeS001G027082P00AtanH3)) = q11EdgeS001G027082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P00AtanDown ^ 2) 2 3 q11EdgeS001G027082P00AtanH3 q11EdgeS001G027082P00AtanH2 q11EdgeS001G027082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_efc8b9f860eaf757 : q11EdgeS001G027082P00AtanH1 = N3.frac (351798267666222002312287532699524780195281650795743159323549710916591089600105710373694454529986541) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G027082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P00AtanH1_exact : hsum (-q11EdgeS001G027082P00AtanDown ^ 2) 1 5 = q11EdgeS001G027082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G027082P00AtanDown = N3.frac (60534702599) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60534702599 : Int) * (60534702599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3664450218749377354801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanDown) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P00AtanDown ^ 2) = (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanDown) := pow_two q11EdgeS001G027082P00AtanDown
  have hBridge8 : (q11EdgeS001G027082P00AtanDown ^ 2) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P00AtanDown ^ 2)) = N3.frac (-3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P00AtanH1 = N3.frac (351798267666222002312287532699524780195281650795743159323549710916591089600105710373694454529986541) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_efc8b9f860eaf757
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P00AtanH2 = N3.frac (174540032623623687862220388122048028644062065807161637386423350584233063299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_79c869f8a0adcc35
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3664450218749377354801 : Int) * (174540032623623687862220388122048028644062065807161637386423350584233063299 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-639593260728161282891048818451318714164595393104547717712154374075165153699980380094289814548499 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P00AtanDown ^ 2)) * q11EdgeS001G027082P00AtanH2) = N3.frac (-639593260728161282891048818451318714164595393104547717712154374075165153699980380094289814548499) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-639593260728161282891048818451318714164595393104547717712154374075165153699980380094289814548499 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351798267666222002312287532699524780195281650795743159323549710916591089600105710373694454529986541 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082P00AtanDown ^ 2)) * q11EdgeS001G027082P00AtanH2)) = N3.frac (351798267666222002312287532699524780195281650795743159323549710916591089600105710373694454529986541) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351798267666222002312287532699524780195281650795743159323549710916591089600105710373694454529986541 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351798267666222002312287532699524780195281650795743159323549710916591089600105710373694454529986541 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082P00AtanDown ^ 2)) * q11EdgeS001G027082P00AtanH2)) = q11EdgeS001G027082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P00AtanDown ^ 2) 1 4 q11EdgeS001G027082P00AtanH2 q11EdgeS001G027082P00AtanH1 q11EdgeS001G027082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_190edaabea29cff7 : q11EdgeS001G027082P00AtanH0 = N3.frac (1276924542414114612656823043976541414347127664852103286841826704411433561317362123174603826770170612117518070302681297487779) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G027082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P00AtanH0_exact : hsum (-q11EdgeS001G027082P00AtanDown ^ 2) 0 6 = q11EdgeS001G027082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G027082P00AtanDown = N3.frac (60534702599) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60534702599 : Int) * (60534702599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3664450218749377354801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanDown) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P00AtanDown ^ 2) = (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanDown) := pow_two q11EdgeS001G027082P00AtanDown
  have hBridge8 : (q11EdgeS001G027082P00AtanDown ^ 2) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P00AtanDown ^ 2)) = N3.frac (-3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P00AtanH0 = N3.frac (1276924542414114612656823043976541414347127664852103286841826704411433561317362123174603826770170612117518070302681297487779) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_190edaabea29cff7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P00AtanH1 = N3.frac (351798267666222002312287532699524780195281650795743159323549710916591089600105710373694454529986541) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_efc8b9f860eaf757
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3664450218749377354801 : Int) * (351798267666222002312287532699524780195281650795743159323549710916591089600105710373694454529986541 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1289147238905139222856946164949463446076702598362352009349677076187011580974268167070623103497614443253999823828711733341 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P00AtanDown ^ 2)) * q11EdgeS001G027082P00AtanH1) = N3.frac (-1289147238905139222856946164949463446076702598362352009349677076187011580974268167070623103497614443253999823828711733341) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1289147238905139222856946164949463446076702598362352009349677076187011580974268167070623103497614443253999823828711733341 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276924542414114612656823043976541414347127664852103286841826704411433561317362123174603826770170612117518070302681297487779 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082P00AtanDown ^ 2)) * q11EdgeS001G027082P00AtanH1)) = N3.frac (1276924542414114612656823043976541414347127664852103286841826704411433561317362123174603826770170612117518070302681297487779) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276924542414114612656823043976541414347127664852103286841826704411433561317362123174603826770170612117518070302681297487779 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276924542414114612656823043976541414347127664852103286841826704411433561317362123174603826770170612117518070302681297487779 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082P00AtanDown ^ 2)) * q11EdgeS001G027082P00AtanH1)) = q11EdgeS001G027082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P00AtanDown ^ 2) 0 5 q11EdgeS001G027082P00AtanH1 q11EdgeS001G027082P00AtanH0 q11EdgeS001G027082P00AtanH1_exact hBridge33
theorem q11EdgeS001G027082P00AtanP0_exact : (q11EdgeS001G027082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G027082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G027082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b15177c16072e59b : q11EdgeS001G027082P00AtanP1 = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G027082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P00AtanP1_exact : (q11EdgeS001G027082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G027082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G027082P00AtanP1 = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b15177c16072e59b
  have hBridge2 : q11EdgeS001G027082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082P00AtanDown = N3.frac (60534702599) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60534702599 : Int) * (60534702599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3664450218749377354801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanDown) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P00AtanDown ^ 2) = (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanDown) := pow_two q11EdgeS001G027082P00AtanDown
  have hBridge10 : (q11EdgeS001G027082P00AtanDown ^ 2) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3664450218749377354801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3664450218749377354801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P00AtanP0 * (q11EdgeS001G027082P00AtanDown ^ 2)) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3664450218749377354801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3664450218749377354801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P00AtanP0 * (q11EdgeS001G027082P00AtanDown ^ 2)) = q11EdgeS001G027082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P00AtanDown ^ 2) 0 q11EdgeS001G027082P00AtanP0 q11EdgeS001G027082P00AtanP1 q11EdgeS001G027082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4f4a95c42485078b : q11EdgeS001G027082P00AtanP2 = N3.frac (13428195405692359546891142013124543837749601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G027082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P00AtanP2_exact : (q11EdgeS001G027082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G027082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G027082P00AtanP2 = N3.frac (13428195405692359546891142013124543837749601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f4a95c42485078b
  have hBridge2 : q11EdgeS001G027082P00AtanP1 = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b15177c16072e59b
  have hBridge3 : q11EdgeS001G027082P00AtanDown = N3.frac (60534702599) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60534702599 : Int) * (60534702599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3664450218749377354801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanDown) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P00AtanDown ^ 2) = (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanDown) := pow_two q11EdgeS001G027082P00AtanDown
  have hBridge10 : (q11EdgeS001G027082P00AtanDown ^ 2) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3664450218749377354801 : Int) * (3664450218749377354801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (13428195405692359546891142013124543837749601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P00AtanP1 * (q11EdgeS001G027082P00AtanDown ^ 2)) = N3.frac (13428195405692359546891142013124543837749601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13428195405692359546891142013124543837749601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (13428195405692359546891142013124543837749601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P00AtanP1 * (q11EdgeS001G027082P00AtanDown ^ 2)) = q11EdgeS001G027082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P00AtanDown ^ 2) 1 q11EdgeS001G027082P00AtanP1 q11EdgeS001G027082P00AtanP2 q11EdgeS001G027082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e73eec29484e62e2 : q11EdgeS001G027082P00AtanP3 = N3.frac (49206953591798750935408308027488696452285390699965578925973184401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G027082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P00AtanP3_exact : (q11EdgeS001G027082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G027082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G027082P00AtanP3 = N3.frac (49206953591798750935408308027488696452285390699965578925973184401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e73eec29484e62e2
  have hBridge2 : q11EdgeS001G027082P00AtanP2 = N3.frac (13428195405692359546891142013124543837749601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f4a95c42485078b
  have hBridge3 : q11EdgeS001G027082P00AtanDown = N3.frac (60534702599) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60534702599 : Int) * (60534702599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3664450218749377354801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanDown) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P00AtanDown ^ 2) = (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanDown) := pow_two q11EdgeS001G027082P00AtanDown
  have hBridge10 : (q11EdgeS001G027082P00AtanDown ^ 2) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13428195405692359546891142013124543837749601 : Int) * (3664450218749377354801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (49206953591798750935408308027488696452285390699965578925973184401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P00AtanP2 * (q11EdgeS001G027082P00AtanDown ^ 2)) = N3.frac (49206953591798750935408308027488696452285390699965578925973184401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49206953591798750935408308027488696452285390699965578925973184401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (49206953591798750935408308027488696452285390699965578925973184401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P00AtanP2 * (q11EdgeS001G027082P00AtanDown ^ 2)) = q11EdgeS001G027082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P00AtanDown ^ 2) 2 q11EdgeS001G027082P00AtanP2 q11EdgeS001G027082P00AtanP3 q11EdgeS001G027082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e19166fa3b2d1005 : q11EdgeS001G027082P00AtanP4 = N3.frac (180316431853457392597822392173854205985631519891045297481655652817695024939079975659201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G027082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P00AtanP4_exact : (q11EdgeS001G027082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G027082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G027082P00AtanP4 = N3.frac (180316431853457392597822392173854205985631519891045297481655652817695024939079975659201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e19166fa3b2d1005
  have hBridge2 : q11EdgeS001G027082P00AtanP3 = N3.frac (49206953591798750935408308027488696452285390699965578925973184401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e73eec29484e62e2
  have hBridge3 : q11EdgeS001G027082P00AtanDown = N3.frac (60534702599) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60534702599 : Int) * (60534702599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3664450218749377354801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanDown) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P00AtanDown ^ 2) = (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanDown) := pow_two q11EdgeS001G027082P00AtanDown
  have hBridge10 : (q11EdgeS001G027082P00AtanDown ^ 2) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49206953591798750935408308027488696452285390699965578925973184401 : Int) * (3664450218749377354801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (180316431853457392597822392173854205985631519891045297481655652817695024939079975659201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P00AtanP3 * (q11EdgeS001G027082P00AtanDown ^ 2)) = N3.frac (180316431853457392597822392173854205985631519891045297481655652817695024939079975659201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (180316431853457392597822392173854205985631519891045297481655652817695024939079975659201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (180316431853457392597822392173854205985631519891045297481655652817695024939079975659201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P00AtanP3 * (q11EdgeS001G027082P00AtanDown ^ 2)) = q11EdgeS001G027082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P00AtanDown ^ 2) 3 q11EdgeS001G027082P00AtanP3 q11EdgeS001G027082P00AtanP4 q11EdgeS001G027082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_70f15c447ec02c80 : q11EdgeS001G027082P00AtanP5 = N3.frac (660760588149509137088300529858076240904313236926953005993968648722408108326000173598579276485897511637174001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G027082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P00AtanP5_exact : (q11EdgeS001G027082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G027082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G027082P00AtanP5 = N3.frac (660760588149509137088300529858076240904313236926953005993968648722408108326000173598579276485897511637174001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_70f15c447ec02c80
  have hBridge2 : q11EdgeS001G027082P00AtanP4 = N3.frac (180316431853457392597822392173854205985631519891045297481655652817695024939079975659201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e19166fa3b2d1005
  have hBridge3 : q11EdgeS001G027082P00AtanDown = N3.frac (60534702599) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60534702599 : Int) * (60534702599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3664450218749377354801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanDown) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P00AtanDown ^ 2) = (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanDown) := pow_two q11EdgeS001G027082P00AtanDown
  have hBridge10 : (q11EdgeS001G027082P00AtanDown ^ 2) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (180316431853457392597822392173854205985631519891045297481655652817695024939079975659201 : Int) * (3664450218749377354801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (660760588149509137088300529858076240904313236926953005993968648722408108326000173598579276485897511637174001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P00AtanP4 * (q11EdgeS001G027082P00AtanDown ^ 2)) = N3.frac (660760588149509137088300529858076240904313236926953005993968648722408108326000173598579276485897511637174001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (660760588149509137088300529858076240904313236926953005993968648722408108326000173598579276485897511637174001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (660760588149509137088300529858076240904313236926953005993968648722408108326000173598579276485897511637174001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P00AtanP4 * (q11EdgeS001G027082P00AtanDown ^ 2)) = q11EdgeS001G027082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P00AtanDown ^ 2) 4 q11EdgeS001G027082P00AtanP4 q11EdgeS001G027082P00AtanP5 q11EdgeS001G027082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_49600ef26d930135 : q11EdgeS001G027082P00AtanP6 = N3.frac (2421324281785435995700446906545753724272003051552718482530203759188589537779901507563483948472999545869198100919435785728349728801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G027082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P00AtanP6_exact : (q11EdgeS001G027082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G027082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G027082P00AtanP6 = N3.frac (2421324281785435995700446906545753724272003051552718482530203759188589537779901507563483948472999545869198100919435785728349728801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_49600ef26d930135
  have hBridge2 : q11EdgeS001G027082P00AtanP5 = N3.frac (660760588149509137088300529858076240904313236926953005993968648722408108326000173598579276485897511637174001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_70f15c447ec02c80
  have hBridge3 : q11EdgeS001G027082P00AtanDown = N3.frac (60534702599) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60534702599 : Int) * (60534702599 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3664450218749377354801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanDown) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P00AtanDown ^ 2) = (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanDown) := pow_two q11EdgeS001G027082P00AtanDown
  have hBridge10 : (q11EdgeS001G027082P00AtanDown ^ 2) = N3.frac (3664450218749377354801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (660760588149509137088300529858076240904313236926953005993968648722408108326000173598579276485897511637174001 : Int) * (3664450218749377354801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2421324281785435995700446906545753724272003051552718482530203759188589537779901507563483948472999545869198100919435785728349728801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P00AtanP5 * (q11EdgeS001G027082P00AtanDown ^ 2)) = N3.frac (2421324281785435995700446906545753724272003051552718482530203759188589537779901507563483948472999545869198100919435785728349728801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2421324281785435995700446906545753724272003051552718482530203759188589537779901507563483948472999545869198100919435785728349728801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2421324281785435995700446906545753724272003051552718482530203759188589537779901507563483948472999545869198100919435785728349728801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P00AtanP5 * (q11EdgeS001G027082P00AtanDown ^ 2)) = q11EdgeS001G027082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P00AtanDown ^ 2) 5 q11EdgeS001G027082P00AtanP5 q11EdgeS001G027082P00AtanP6 q11EdgeS001G027082P00AtanP5_exact hBridge19
def q11EdgeS001G027082P00AtanSeries : QI := ⟨((1214822012464435531947416818927555102530832738613310615859973867631528724064847122265760763494207129530874679097639804048046497672214984066675151627964721984343 : Rat) / (6435 * 2 ^ 520)), ((1214822012484524128977104069618950002687787981136183449159351939673943123937133370784616366811001654372665683724088304097239083126444602254275413414442154527913 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G027082P00AtanShifted : QI := ⟨((1214822012464435531947416818927555102530832738613310615859973867631528724064847122265760763494207129530874679097639804048046497672214984066675151627964721984343 : Rat) / (6435 * 2 ^ 520)), ((1214822012484524128977104069618950002687787981136183449159351939673943123937133370784616366811001654372665683724088304097239083126444602254275413414442154527913 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G027082P00AtanPositive : QI := ⟨((638582622624071043247750492183121900571871767194098211232653832659075764746267710019152236214982602839105542343430191951649070511992122652751553546800303745287751966014718651 : Rat) / (122737884521484375 * 2 ^ 520)), ((638582622624454202830653871300110007946954289998894329905638911707870889289379886521732936694102939687942683053223085365238354261834576923901617285974629193341203211897388357 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS001G027082P00AtanValue : QI := ⟨((1666635176081 : Rat) / 1099511627776), ((1666635176083 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9a751a30b456b0a3 : q11EdgeS001G027082P00AtanSeries.lo = N3.frac (1214822012464435531947416818927555102530832738613310615859973867631528724064847122265760763494207129530874679097639804048046497672214984066675151627964721984343) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca2e7568a1b285e3 : q11EdgeS001G027082P00AtanSeries.hi = N3.frac (1214822012484524128977104069618950002687787981136183449159351939673943123937133370784616366811001654372665683724088304097239083126444602254275413414442154527913) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P00AtanSeries_exact : atser q11EdgeS001G027082P00AtanRatio = q11EdgeS001G027082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G027082P00AtanRatio q11EdgeS001G027082P00AtanDown q11EdgeS001G027082P00AtanUp q11EdgeS001G027082P00AtanH0 q11EdgeS001G027082P00AtanP6 q11EdgeS001G027082P00AtanSeries
    q11EdgeS001G027082P00AtanDown_exact q11EdgeS001G027082P00AtanUp_exact q11EdgeS001G027082P00AtanH0_exact q11EdgeS001G027082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P00AtanDown = N3.frac (60534702599) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G027082P00AtanUp = N3.frac (7566837825) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G027082P00AtanH0 = N3.frac (1276924542414114612656823043976541414347127664852103286841826704411433561317362123174603826770170612117518070302681297487779) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_190edaabea29cff7
  have hBridge7 : q11EdgeS001G027082P00AtanP6 = N3.frac (2421324281785435995700446906545753724272003051552718482530203759188589537779901507563483948472999545869198100919435785728349728801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_49600ef26d930135
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (60534702599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60534702599 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G027082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (60534702599 : Int) * (1276924542414114612656823043976541414347127664852103286841826704411433561317362123174603826770170612117518070302681297487779 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (77298247416402589577080864215289832850110204941707417788600369505442411969593946781561848403179592729023742023781186255702147602037621 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanH0) = N3.frac (77298247416402589577080864215289832850110204941707417788600369505442411969593946781561848403179592729023742023781186255702147602037621) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (60534702599 : Int) * (2421324281785435995700446906545753724272003051552718482530203759188589537779901507563483948472999545869198100919435785728349728801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (146574145293618640729275996179136748085102352507764278509936461597353081223789212479867249933123267690653965993773633747943539436030839853799 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanP6) = N3.frac (146574145293618640729275996179136748085102352507764278509936461597353081223789212479867249933123267690653965993773633747943539436030839853799) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (146574145293618640729275996179136748085102352507764278509936461597353081223789212479867249933123267690653965993773633747943539436030839853799 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (146574145293618640729275996179136748085102352507764278509936461597353081223789212479867249933123267690653965993773633747943539436030839853799 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanP6) / (13 : Rat)) = N3.frac (146574145293618640729275996179136748085102352507764278509936461597353081223789212479867249933123267690653965993773633747943539436030839853799) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((77298247416402589577080864215289832850110204941707417788600369505442411969593946781561848403179592729023742023781186255702147602037621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (146574145293618640729275996179136748085102352507764278509936461597353081223789212479867249933123267690653965993773633747943539436030839853799 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1214822012464435531947416818927555102530832738613310615859973867631528724064847122265760763494207129530874679097639804048046497672214984066675151627964721984343 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanH0) - ((q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanP6) / (13 : Rat))) = N3.frac (1214822012464435531947416818927555102530832738613310615859973867631528724064847122265760763494207129530874679097639804048046497672214984066675151627964721984343) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((77298247416402589577080864215289832850110204941707417788600369505442411969593946781561848403179592729023742023781186255702147602037621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (146574145293618640729275996179136748085102352507764278509936461597353081223789212479867249933123267690653965993773633747943539436030839853799 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1214822012464435677055820659610009424514068955958691220111302850318164448901944103645311175045527484599452112889674817795472831508112394530779193298496177245353 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanH0) + ((q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanP6) / (13 : Rat))) = N3.frac (1214822012464435677055820659610009424514068955958691220111302850318164448901944103645311175045527484599452112889674817795472831508112394530779193298496177245353) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7566837825 : Int) * 1099511627776 - (60534702599 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G027082P00AtanUp - q11EdgeS001G027082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1214822012464435677055820659610009424514068955958691220111302850318164448901944103645311175045527484599452112889674817795472831508112394530779193298496177245353 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1214822012484524128977104069618950002687787981136183449159351939673943123937133370784616366811001654372665683724088304097239083126444602254275413414442154527913 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanH0) + ((q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G027082P00AtanUp - q11EdgeS001G027082P00AtanDown)) = N3.frac (1214822012484524128977104069618950002687787981136183449159351939673943123937133370784616366811001654372665683724088304097239083126444602254275413414442154527913) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G027082P00AtanSeries.lo = N3.frac (1214822012464435531947416818927555102530832738613310615859973867631528724064847122265760763494207129530874679097639804048046497672214984066675151627964721984343) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a751a30b456b0a3
  have hBridge52 : q11EdgeS001G027082P00AtanSeries.hi = N3.frac (1214822012484524128977104069618950002687787981136183449159351939673943123937133370784616366811001654372665683724088304097239083126444602254275413414442154527913) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca2e7568a1b285e3
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1214822012464435531947416818927555102530832738613310615859973867631528724064847122265760763494207129530874679097639804048046497672214984066675151627964721984343 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1214822012464435531947416818927555102530832738613310615859973867631528724064847122265760763494207129530874679097639804048046497672214984066675151627964721984343 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanH0) - ((q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanP6) / (13 : Rat))) = q11EdgeS001G027082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1214822012484524128977104069618950002687787981136183449159351939673943123937133370784616366811001654372665683724088304097239083126444602254275413414442154527913 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1214822012484524128977104069618950002687787981136183449159351939673943123937133370784616366811001654372665683724088304097239083126444602254275413414442154527913 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanH0) + ((q11EdgeS001G027082P00AtanDown * q11EdgeS001G027082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G027082P00AtanUp - q11EdgeS001G027082P00AtanDown)) = q11EdgeS001G027082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_92524ab3522f45f0 : q11EdgeS001G027082P00AtanShifted.lo = N3.frac (1214822012464435531947416818927555102530832738613310615859973867631528724064847122265760763494207129530874679097639804048046497672214984066675151627964721984343) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b9b473d58f735e7 : q11EdgeS001G027082P00AtanShifted.hi = N3.frac (1214822012484524128977104069618950002687787981136183449159351939673943123937133370784616366811001654372665683724088304097239083126444602254275413414442154527913) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P00AtanShifted_exact : atanS q11EdgeS001G027082P00AtanReduced = q11EdgeS001G027082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G027082P00AtanReduced q11EdgeS001G027082P00AtanRatio q11EdgeS001G027082P00AtanIndex q11EdgeS001G027082P00AtanSeries q11EdgeS001G027082P00AtanShifted
    q11EdgeS001G027082P00AtanIndex_exact q11EdgeS001G027082P00AtanRatio_exact q11EdgeS001G027082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P00AtanSeries.lo = N3.frac (1214822012464435531947416818927555102530832738613310615859973867631528724064847122265760763494207129530874679097639804048046497672214984066675151627964721984343) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a751a30b456b0a3
  have hBridge5 : q11EdgeS001G027082P00AtanSeries.hi = N3.frac (1214822012484524128977104069618950002687787981136183449159351939673943123937133370784616366811001654372665683724088304097239083126444602254275413414442154527913) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca2e7568a1b285e3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1214822012464435531947416818927555102530832738613310615859973867631528724064847122265760763494207129530874679097639804048046497672214984066675151627964721984343 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1214822012464435531947416818927555102530832738613310615859973867631528724064847122265760763494207129530874679097639804048046497672214984066675151627964721984343 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G027082P00AtanSeries.lo) = N3.frac (1214822012464435531947416818927555102530832738613310615859973867631528724064847122265760763494207129530874679097639804048046497672214984066675151627964721984343) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1214822012484524128977104069618950002687787981136183449159351939673943123937133370784616366811001654372665683724088304097239083126444602254275413414442154527913 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1214822012484524128977104069618950002687787981136183449159351939673943123937133370784616366811001654372665683724088304097239083126444602254275413414442154527913 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G027082P00AtanSeries.hi) = N3.frac (1214822012484524128977104069618950002687787981136183449159351939673943123937133370784616366811001654372665683724088304097239083126444602254275413414442154527913) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G027082P00AtanShifted.lo = N3.frac (1214822012464435531947416818927555102530832738613310615859973867631528724064847122265760763494207129530874679097639804048046497672214984066675151627964721984343) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92524ab3522f45f0
  have hBridge17 : q11EdgeS001G027082P00AtanShifted.hi = N3.frac (1214822012484524128977104069618950002687787981136183449159351939673943123937133370784616366811001654372665683724088304097239083126444602254275413414442154527913) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b9b473d58f735e7
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1214822012464435531947416818927555102530832738613310615859973867631528724064847122265760763494207129530874679097639804048046497672214984066675151627964721984343 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1214822012464435531947416818927555102530832738613310615859973867631528724064847122265760763494207129530874679097639804048046497672214984066675151627964721984343 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G027082P00AtanSeries.lo) = q11EdgeS001G027082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1214822012484524128977104069618950002687787981136183449159351939673943123937133370784616366811001654372665683724088304097239083126444602254275413414442154527913 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1214822012484524128977104069618950002687787981136183449159351939673943123937133370784616366811001654372665683724088304097239083126444602254275413414442154527913 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G027082P00AtanSeries.hi) = q11EdgeS001G027082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G027082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_044eaed441325995 : q11EdgeS001G027082P00AtanPositive.lo = N3.frac (638582622624071043247750492183121900571871767194098211232653832659075764746267710019152236214982602839105542343430191951649070511992122652751553546800303745287751966014718651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_acbba084bb3a4c4f : q11EdgeS001G027082P00AtanPositive.hi = N3.frac (638582622624454202830653871300110007946954289998894329905638911707870889289379886521732936694102939687942683053223085365238354261834576923901617285974629193341203211897388357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P00AtanPositive_exact : atanP q11EdgeS001G027082P00AtanMagnitude = q11EdgeS001G027082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G027082P00AtanMagnitude q11EdgeS001G027082P00AtanReduced q11EdgeS001G027082P00AtanShifted q11EdgeS001G027082P00AtanPositive
    q11EdgeS001G027082P00AtanReduced_exact q11EdgeS001G027082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P00AtanMagnitude = N3.frac (673539192018514255479) (37082367887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt7 : (1 : Int) * 37082367887500000000 < (673539192018514255479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 636456824131014255478 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G027082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G027082P00AtanShifted.lo = N3.frac (1214822012464435531947416818927555102530832738613310615859973867631528724064847122265760763494207129530874679097639804048046497672214984066675151627964721984343) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92524ab3522f45f0
  have hBridge24 : q11EdgeS001G027082P00AtanShifted.hi = N3.frac (1214822012484524128977104069618950002687787981136183449159351939673943123937133370784616366811001654372665683724088304097239083126444602254275413414442154527913) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b9b473d58f735e7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1214822012484524128977104069618950002687787981136183449159351939673943123937133370784616366811001654372665683724088304097239083126444602254275413414442154527913 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (638582622624071043247750492183121900571871767194098211232653832659075764746267710019152236214982602839105542343430191951649070511992122652751553546800303745287751966014718651 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082P00AtanShifted.hi) = N3.frac (638582622624071043247750492183121900571871767194098211232653832659075764746267710019152236214982602839105542343430191951649070511992122652751553546800303745287751966014718651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1214822012464435531947416818927555102530832738613310615859973867631528724064847122265760763494207129530874679097639804048046497672214984066675151627964721984343 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (638582622624454202830653871300110007946954289998894329905638911707870889289379886521732936694102939687942683053223085365238354261834576923901617285974629193341203211897388357 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082P00AtanShifted.lo) = N3.frac (638582622624454202830653871300110007946954289998894329905638911707870889289379886521732936694102939687942683053223085365238354261834576923901617285974629193341203211897388357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G027082P00AtanPositive.lo = N3.frac (638582622624071043247750492183121900571871767194098211232653832659075764746267710019152236214982602839105542343430191951649070511992122652751553546800303745287751966014718651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_044eaed441325995
  have hBridge46 : q11EdgeS001G027082P00AtanPositive.hi = N3.frac (638582622624454202830653871300110007946954289998894329905638911707870889289379886521732936694102939687942683053223085365238354261834576923901617285974629193341203211897388357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acbba084bb3a4c4f
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (638582622624071043247750492183121900571871767194098211232653832659075764746267710019152236214982602839105542343430191951649070511992122652751553546800303745287751966014718651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (638582622624071043247750492183121900571871767194098211232653832659075764746267710019152236214982602839105542343430191951649070511992122652751553546800303745287751966014718651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082P00AtanShifted.hi) = q11EdgeS001G027082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (638582622624454202830653871300110007946954289998894329905638911707870889289379886521732936694102939687942683053223085365238354261834576923901617285974629193341203211897388357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (638582622624454202830653871300110007946954289998894329905638911707870889289379886521732936694102939687942683053223085365238354261834576923901617285974629193341203211897388357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082P00AtanShifted.lo) = q11EdgeS001G027082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G027082P00AtanValue_exact : atanI q11EdgeS001G027082P00AtanArgument = q11EdgeS001G027082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G027082P00AtanArgument q11EdgeS001G027082P00AtanMagnitude q11EdgeS001G027082P00AtanPositive q11EdgeS001G027082P00AtanValue
    q11EdgeS001G027082P00AtanMagnitude_exact q11EdgeS001G027082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P00AtanArgument = N3.frac (673539192018514255479) (37082367887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt7 : (0 : Int) * 37082367887500000000 ≤ (673539192018514255479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673539192018514255479 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G027082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082P00AtanPositive.lo = N3.frac (638582622624071043247750492183121900571871767194098211232653832659075764746267710019152236214982602839105542343430191951649070511992122652751553546800303745287751966014718651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_044eaed441325995
  have hBridge10 : q11EdgeS001G027082P00AtanPositive.hi = N3.frac (638582622624454202830653871300110007946954289998894329905638911707870889289379886521732936694102939687942683053223085365238354261834576923901617285974629193341203211897388357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acbba084bb3a4c4f
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1666635176081 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (638582622624071043247750492183121900571871767194098211232653832659075764746267710019152236214982602839105542343430191951649070511992122652751553546800303745287751966014718651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 210074242339049900569968087256102503426749871154346633799576476227785583568922935421670216683431059992442685560844425762787845923616931530088635245946266468587535535676850176 rfl
  have hInt13 : (638582622624071043247750492183121900571871767194098211232653832659075764746267710019152236214982602839105542343430191951649070511992122652751553546800303745287751966014718651 : Int) * 1099511627776 < ((1666635176081 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 211211128897183558100729426725609507463531960171395804606923122846186836028358679791806644198912805032876430686372555376098414993838518555874746254806424731412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS001G027082P00AtanPositive.lo) = N3.frac (1666635176081) 1099511627776 := root129_rdn_cert (1666635176081 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1666635176083 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (638582622624454202830653871300110007946954289998894329905638911707870889289379886521732936694102939687942683053223085365238354261834576923901617285974629193341203211897388357 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 210077287798884034949710047684845723966489581769297497293837995083730639290365968808098025051446229517063830326050019123123664229211738869840925361224285283696921888300204031 rfl
  have hInt17 : (638582622624454202830653871300110007946954289998894329905638911707870889289379886521732936694102939687942683053223085365238354261834576923901617285974629193341203211897388357 : Int) * 1099511627776 ≤ (1666635176083 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 211208083437349423720987466296866286923792249556444941112661603990241780306915646405378835830897635508255285921166962015762596688243711216122456139528405916303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS001G027082P00AtanPositive.hi) = N3.frac (1666635176083) 1099511627776 := root129_rup_cert (1666635176083 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G027082P00AtanValue.lo = N3.frac (1666635176081) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G027082P00AtanValue.hi = N3.frac (1666635176083) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1666635176081 : Int) * 1099511627776 = (1666635176081 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G027082P00AtanPositive.lo) = q11EdgeS001G027082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1666635176083 : Int) * 1099511627776 = (1666635176083 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G027082P00AtanPositive.hi) = q11EdgeS001G027082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G027082P00 : EV := ⟨⟨((-88495518337 : Rat) / 274877906944), ((-353982073345 : Rat) / 1099511627776)⟩, ⟨((1686152719725 : Rat) / 2199023255552), ((1686152719727 : Rat) / 2199023255552)⟩, ⟨((1666635176081 : Rat) / 1099511627776), ((1666635176083 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G027082P00AtU_exact : edge q11EdgeS001G027082P00U q11EdgeS001G027082Y = q11EdgeS001G027082P00 := by
  refine q11Edge082_exact q11EdgeS001G027082P00U q11EdgeS001G027082Y q11EdgeS001G027082P00LogArgument q11EdgeS001G027082P00AtanArgument q11EdgeS001G027082P00LogValue q11EdgeS001G027082P00AtanValue q11EdgeS001G027082P00
    q11EdgeS001G027082P00LogArgument_exact q11EdgeS001G027082P00AtanArgument_exact q11EdgeS001G027082P00LogValue_exact q11EdgeS001G027082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P00U = N3.frac (673539192018514255479) (313339100403512605000) := rfl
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
  have hInt18 : (0 : Int) * 313339100403512605000 ≤ (673539192018514255479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673539192018514255479 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G027082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62667820080702521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62667820080702520 rfl
  have hInt22 : (0 : Int) * 62667820080702521 ≤ (7416473577500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7416473577500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G027082P00LogValue.lo = N3.frac (1686152719725) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G027082P00LogValue.hi = N3.frac (1686152719727) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1686152719725 : Int) * (2199023255552 : Int) = (1686152719725 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P00LogValue.lo) = N3.frac (1686152719725) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1686152719727 : Int) * (2199023255552 : Int) = (1686152719727 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P00LogValue.hi) = N3.frac (1686152719727) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G027082P00AtanValue.lo = N3.frac (1666635176081) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G027082P00AtanValue.hi = N3.frac (1666635176083) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1686152719725 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-512870535827 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P00LogValue.lo) - (1 : Rat)) = N3.frac (-512870535827) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (673539192018514255479 : Int) * (-512870535827 : Int) * (689039968661067285503368232960000 : Int) = (-345438406311020047911952700546133 : Int) * 313339100403512605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P00LogValue.lo) - (1 : Rat))) = N3.frac (-345438406311020047911952700546133) (689039968661067285503368232960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7416473577500000 : Int) * (1666635176081 : Int) * (2153249902065835267198025728 : Int) = (386267367085524890618046875 : Int) * 62667820080702521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G027082Y * q11EdgeS001G027082P00AtanValue.lo) = N3.frac (386267367085524890618046875) (2153249902065835267198025728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-345438406311020047911952700546133 : Int) * 2153249902065835267198025728 + (386267367085524890618046875 : Int) * 689039968661067285503368232960000) * (689039968661067285503368232960000 : Int) = (-221832848843652082914177700546133 : Int) * 689039968661067285503368232960000 * 2153249902065835267198025728 := rfl
  have hBridge57 : ((q11EdgeS001G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P00AtanValue.lo)) = N3.frac (-221832848843652082914177700546133) (689039968661067285503368232960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1686152719727 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-512870535825 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P00LogValue.hi) - (1 : Rat)) = N3.frac (-512870535825) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27561598746442691420134729318400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (673539192018514255479 : Int) * (-512870535825 : Int) * (27561598746442691420134729318400 : Int) = (-13817536252386918781116626881407 : Int) * 313339100403512605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P00LogValue.hi) - (1 : Rat))) = N3.frac (-13817536252386918781116626881407) (27561598746442691420134729318400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7416473577500000 : Int) * (1666635176083 : Int) * (2153249902065835267198025728 : Int) = (386267367085988420216640625 : Int) * 62667820080702521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G027082Y * q11EdgeS001G027082P00AtanValue.hi) = N3.frac (386267367085988420216640625) (2153249902065835267198025728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27561598746442691420134729318400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27561598746442691420134729318400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-13817536252386918781116626881407 : Int) * 2153249902065835267198025728 + (386267367085988420216640625 : Int) * 27561598746442691420134729318400) * (27561598746442691420134729318400 : Int) = (-8873313953686267002343626881407 : Int) * 27561598746442691420134729318400 * 2153249902065835267198025728 := rfl
  have hBridge77 : ((q11EdgeS001G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P00AtanValue.hi)) = N3.frac (-8873313953686267002343626881407) (27561598746442691420134729318400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (689039968661067285503368232960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-353982073348 : Int) * 689039968661067285503368232960000 ≤ (-221832848843652082914177700546133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14280199436109704700492137889792 rfl
  have hInt80 : (-221832848843652082914177700546133 : Int) * 1099511627776 < ((-353982073348 : Int)+1) * 689039968661067285503368232960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 674759769224957580802876095070207 rfl
  have hBridge81 : (rdn ((q11EdgeS001G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P00AtanValue.lo))) = N3.frac (-353982073348) 1099511627776 := root129_rdn_cert (-353982073348 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27561598746442691420134729318400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-353982073345 : Int)-1) * 27561598746442691420134729318400 < (-8873313953686267002343626881407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11216743503979455512324308205567 rfl
  have hInt84 : (-8873313953686267002343626881407 : Int) * 1099511627776 ≤ (-353982073345 : Int) * 27561598746442691420134729318400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16344855242463235907810421112832 rfl
  have hBridge85 : (rup ((q11EdgeS001G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P00AtanValue.hi))) = N3.frac (-353982073345) 1099511627776 := root129_rup_cert (-353982073345 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G027082P00.g.lo = N3.frac (-88495518337) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-353982073348 : Int) * 274877906944 = (-88495518337 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P00AtanValue.lo))) = q11EdgeS001G027082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G027082P00.g.hi = N3.frac (-353982073345) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-353982073345 : Int) * 1099511627776 = (-353982073345 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P00AtanValue.hi))) = q11EdgeS001G027082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G027082P00.l.lo = N3.frac (1686152719725) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1686152719725 : Int) * 2199023255552 = (1686152719725 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P00LogValue.lo) = q11EdgeS001G027082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G027082P00.l.hi = N3.frac (1686152719727) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1686152719727 : Int) * 2199023255552 = (1686152719727 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P00LogValue.hi) = q11EdgeS001G027082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G027082P00.a.lo = N3.frac (1666635176081) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1666635176081 : Int) * 1099511627776 = (1666635176081 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G027082P00AtanValue.lo = q11EdgeS001G027082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G027082P00.a.hi = N3.frac (1666635176083) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1666635176083 : Int) * 1099511627776 = (1666635176083 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G027082P00AtanValue.hi = q11EdgeS001G027082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G027082P00_exact : edge (q11EdgeS001G027082X - pinnedEdge 0) q11EdgeS001G027082Y = q11EdgeS001G027082P00 := by
  rw [q11EdgeS001G027082P00U_exact]
  exact q11EdgeS001G027082P00AtU_exact

end Li2Lean.P0.Q11Data
end
