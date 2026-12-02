/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G014.Coordinates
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
def q11EdgeS000G014082P02U : Rat := ((9531597868017068657989 : Rat) / 5000618474289343805000)
def q11EdgeS000G014082P02LogArgument : Rat := ((90867574622691267831197938473989545453524121 : Rat) / 25006185125403884629324626977491878025000000)
def q11EdgeS000G014082P02AtanArgument : Rat := ((9531597868017068657989 : Rat) / 127344827550000000000)
theorem q11EdgeS000G014082P02U_exact : q11EdgeS000G014082X - pinnedEdge 2 = q11EdgeS000G014082P02U := by
  have hBridge1 : q11EdgeS000G014082X = N3.frac (12031907105161740560489) (5000618474289343805000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031907105161740560489 : Int) * 32 - (16 : Int) * 5000618474289343805000) * (5000618474289343805000 : Int) = (9531597868017068657989 : Int) * 5000618474289343805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G014082X - pinnedEdge 2) = N3.frac (9531597868017068657989) (5000618474289343805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G014082P02U = N3.frac (9531597868017068657989) (5000618474289343805000) := rfl
  have hInt9 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9531597868017068657989 : Int) * 5000618474289343805000 = (9531597868017068657989 : Int) * 5000618474289343805000 := rfl
  have hBridge12 : (q11EdgeS000G014082X - pinnedEdge 2) = q11EdgeS000G014082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G014082P02LogArgument_exact : q11EdgeS000G014082P02U ^ 2 + q11EdgeS000G014082Y ^ 2 = q11EdgeS000G014082P02LogArgument := by
  have hBridge1 : q11EdgeS000G014082P02U = N3.frac (9531597868017068657989) (5000618474289343805000) := rfl
  have hInt2 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9531597868017068657989 : Int) * (9531597868017068657989 : Int) * (25006185125403884629324626977491878025000000 : Int) = (90851357917587528592195438473989545453524121 : Int) * 5000618474289343805000 * 5000618474289343805000 := rfl
  have hBridge6 : (q11EdgeS000G014082P02U * q11EdgeS000G014082P02U) = N3.frac (90851357917587528592195438473989545453524121) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P02U ^ 2) = (q11EdgeS000G014082P02U * q11EdgeS000G014082P02U) := pow_two q11EdgeS000G014082P02U
  have hBridge8 : (q11EdgeS000G014082P02U ^ 2) = N3.frac (90851357917587528592195438473989545453524121) (25006185125403884629324626977491878025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt10 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000247405016155385172985079099675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25468965510000000 : Int) * (25468965510000000 : Int) * (1000247405016155385172985079099675121 : Int) = (648668204149569560100000000000000 : Int) * 1000123694857868761 * 1000123694857868761 := rfl
  have hBridge14 : (q11EdgeS000G014082Y * q11EdgeS000G014082Y) = N3.frac (648668204149569560100000000000000) (1000247405016155385172985079099675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G014082Y ^ 2) = (q11EdgeS000G014082Y * q11EdgeS000G014082Y) := pow_two q11EdgeS000G014082Y
  have hBridge16 : (q11EdgeS000G014082Y ^ 2) = N3.frac (648668204149569560100000000000000) (1000247405016155385172985079099675121) := hBridge15.trans hBridge14
  have hInt17 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000247405016155385172985079099675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((90851357917587528592195438473989545453524121 : Int) * 1000247405016155385172985079099675121 + (648668204149569560100000000000000 : Int) * 25006185125403884629324626977491878025000000) * (25006185125403884629324626977491878025000000 : Int) = (90867574622691267831197938473989545453524121 : Int) * 25006185125403884629324626977491878025000000 * 1000247405016155385172985079099675121 := rfl
  have hBridge21 : ((q11EdgeS000G014082P02U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = N3.frac (90867574622691267831197938473989545453524121) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G014082P02LogArgument = N3.frac (90867574622691267831197938473989545453524121) (25006185125403884629324626977491878025000000) := rfl
  have hInt23 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90867574622691267831197938473989545453524121 : Int) * 25006185125403884629324626977491878025000000 = (90867574622691267831197938473989545453524121 : Int) * 25006185125403884629324626977491878025000000 := rfl
  have hBridge26 : ((q11EdgeS000G014082P02U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = q11EdgeS000G014082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G014082P02AtanArgument_exact : q11EdgeS000G014082P02U / q11EdgeS000G014082Y = q11EdgeS000G014082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G014082P02U = N3.frac (9531597868017068657989) (5000618474289343805000) := rfl
  have hBridge2 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25468965510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9531597868017068657989 : Int) * 1000123694857868761 * (127344827550000000000 : Int) = (9531597868017068657989 : Int) * 5000618474289343805000 * (25468965510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G014082P02U / q11EdgeS000G014082Y) = N3.frac (9531597868017068657989) (127344827550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G014082P02AtanArgument = N3.frac (9531597868017068657989) (127344827550000000000) := rfl
  have hInt10 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9531597868017068657989 : Int) * 127344827550000000000 = (9531597868017068657989 : Int) * 127344827550000000000 := rfl
  have hBridge13 : (q11EdgeS000G014082P02U / q11EdgeS000G014082Y) = q11EdgeS000G014082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G014082P02LogK : Int := 2
def q11EdgeS000G014082P02LogDown : Rat := ((998852427753 : Rat) / 1099511627776)
def q11EdgeS000G014082P02LogUp : Rat := ((499426213877 : Rat) / 549755813888)
def q11EdgeS000G014082P02LogY : Rat := ((-100659200023 : Rat) / 2098364055529)
theorem q11EdgeS000G014082P02LogK_exact : logRed q11EdgeS000G014082P02LogArgument = q11EdgeS000G014082P02LogK := by
  have hBridge1 : q11EdgeS000G014082P02LogArgument = N3.frac (90867574622691267831197938473989545453524121) (25006185125403884629324626977491878025000000) := rfl
  have hInt2 : (25006185125403884629324626977491878025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9898499896509842875869767875309661089117719 : Int) * 90867574622691267831197938473989545453524121 + (35969208157427112910426467726291483974109007 : Int) * 25006185125403884629324626977491878025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G014082P02LogArgument.num = (90867574622691267831197938473989545453524121 : Int) ∧ q11EdgeS000G014082P02LogArgument.den = (25006185125403884629324626977491878025000000 : Nat) := N3.canonical hInt2 (-9898499896509842875869767875309661089117719) (35969208157427112910426467726291483974109007) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 90867574622691267831197938473989545453524121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (90867574622691267831197938473989545453524121 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 90867574622691267831197938473989545453524121 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25006185125403884629324626977491878025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25006185125403884629324626977491878025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25006185125403884629324626977491878025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100024740501615538517298507909967512100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90867574622691267831197938473989545453524121 : Int) * 1 * (100024740501615538517298507909967512100000000 : Int) = (90867574622691267831197938473989545453524121 : Int) * 25006185125403884629324626977491878025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G014082P02LogArgument / pow2z (2 : Int)) = N3.frac (90867574622691267831197938473989545453524121) (100024740501615538517298507909967512100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100024740501615538517298507909967512100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100024740501615538517298507909967512099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (90867574622691267831197938473989545453524121 : Int) * 3 ≤ (4 : Int) * 100024740501615538517298507909967512100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127496238138388350575600216217901412039427637 rfl
  have hBridge42 : (q11EdgeS000G014082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100024740501615538517298507909967512100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100024740501615538517298507909967512099999999 rfl
  have hInt45 : (2 : Int) * 100024740501615538517298507909967512100000000 ≤ (90867574622691267831197938473989545453524121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72553242864842726458996799602033612160572363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G014082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G014082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G014082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 90867574622691267831197938473989545453524121 : Int) - (Nat.log2 25006185125403884629324626977491878025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G014082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G014082P02LogDown_exact : rdn (q11EdgeS000G014082P02LogArgument / pow2z q11EdgeS000G014082P02LogK) = q11EdgeS000G014082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G014082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G014082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P02LogArgument = N3.frac (90867574622691267831197938473989545453524121) (25006185125403884629324626977491878025000000) := rfl
  have hInt10 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100024740501615538517298507909967512100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90867574622691267831197938473989545453524121 : Int) * 1 * (100024740501615538517298507909967512100000000 : Int) = (90867574622691267831197938473989545453524121 : Int) * 25006185125403884629324626977491878025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P02LogArgument / pow2z q11EdgeS000G014082P02LogK) = N3.frac (90867574622691267831197938473989545453524121) (100024740501615538517298507909967512100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100024740501615538517298507909967512100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998852427753 : Int) * 100024740501615538517298507909967512100000000 ≤ (90867574622691267831197938473989545453524121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49917252349533914716219149968243125089584896 rfl
  have hInt18 : (90867574622691267831197938473989545453524121 : Int) * 1099511627776 < ((998852427753 : Int)+1) * 100024740501615538517298507909967512100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50107488152081623801079357941724387010415103 rfl
  have hBridge19 : (rdn (q11EdgeS000G014082P02LogArgument / pow2z q11EdgeS000G014082P02LogK)) = N3.frac (998852427753) 1099511627776 := root129_rdn_cert (998852427753 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082P02LogDown = N3.frac (998852427753) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998852427753 : Int) * 1099511627776 = (998852427753 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G014082P02LogArgument / pow2z q11EdgeS000G014082P02LogK)) = q11EdgeS000G014082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082P02LogUp_exact : rup (q11EdgeS000G014082P02LogArgument / pow2z q11EdgeS000G014082P02LogK) = q11EdgeS000G014082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G014082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G014082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P02LogArgument = N3.frac (90867574622691267831197938473989545453524121) (25006185125403884629324626977491878025000000) := rfl
  have hInt10 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100024740501615538517298507909967512100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90867574622691267831197938473989545453524121 : Int) * 1 * (100024740501615538517298507909967512100000000 : Int) = (90867574622691267831197938473989545453524121 : Int) * 25006185125403884629324626977491878025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P02LogArgument / pow2z q11EdgeS000G014082P02LogK) = N3.frac (90867574622691267831197938473989545453524121) (100024740501615538517298507909967512100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100024740501615538517298507909967512100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998852427754 : Int)-1) * 100024740501615538517298507909967512100000000 < (90867574622691267831197938473989545453524121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49917252349533914716219149968243125089584895 rfl
  have hInt18 : (90867574622691267831197938473989545453524121 : Int) * 1099511627776 ≤ (998852427754 : Int) * 100024740501615538517298507909967512100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50107488152081623801079357941724387010415104 rfl
  have hBridge19 : (rup (q11EdgeS000G014082P02LogArgument / pow2z q11EdgeS000G014082P02LogK)) = N3.frac (998852427754) 1099511627776 := root129_rup_cert (998852427754 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082P02LogUp = N3.frac (499426213877) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998852427754 : Int) * 549755813888 = (499426213877 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G014082P02LogArgument / pow2z q11EdgeS000G014082P02LogK)) = q11EdgeS000G014082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082P02LogY_exact : logCoordinate q11EdgeS000G014082P02LogDown = q11EdgeS000G014082P02LogY := by
  have hBridge1 : q11EdgeS000G014082P02LogDown = N3.frac (998852427753) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((998852427753 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-100659200023 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G014082P02LogDown - (1 : Rat)) = N3.frac (-100659200023) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((998852427753 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2098364055529 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G014082P02LogDown + (1 : Rat)) = N3.frac (2098364055529) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-100659200023 : Int) * 1099511627776 * (2098364055529 : Int) = (-100659200023 : Int) * 1099511627776 * (2098364055529 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G014082P02LogDown - (1 : Rat)) / (q11EdgeS000G014082P02LogDown + (1 : Rat))) = N3.frac (-100659200023) (2098364055529) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G014082P02LogDown = ((q11EdgeS000G014082P02LogDown - (1 : Rat)) / (q11EdgeS000G014082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G014082P02LogDown = N3.frac (-100659200023) (2098364055529) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G014082P02LogY = N3.frac (-100659200023) (2098364055529) := rfl
  have hInt23 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-100659200023 : Int) * 2098364055529 = (-100659200023 : Int) * 2098364055529 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G014082P02LogDown = q11EdgeS000G014082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G014082P02LogH0 : Rat := ((819873860470492174695606191640731861528485311147218667501061015126068192903877374466149797668045295630276145200842823148259444 : Rat) / 819244589353298102711482478042975618365620062831655809315928544564506221453224694611361112106465309665875188161654518863374495)
def q11EdgeS000G014082P02LogH1 : Rat := ((62105612528964585617454919327575013919536729406462246027947288766315378883962110214052753836265454981 : Rat) / 186059523856398301277513642325297619473420018198171437067897115607605020794358654404285979014191435695)
def q11EdgeS000G014082P02LogH2 : Rat := ((8465151934188559526095056890679323135319886652842145752838347459282950476704 : Rat) / 42256179494571700561526657644313898067223389224781411628097609607004959208895)
def q11EdgeS000G014082P02LogH3 : Rat := ((274687291714209984748040018535708345971253291689465 : Rat) / 1919369316300718183723517098264095069479431315962819)
def q11EdgeS000G014082P02LogH4 : Rat := ((48525639275840667058973012 : Rat) / 435910039244075107351514259)
def q11EdgeS000G014082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082P02LogP1 : Rat := ((10132274549270323200529 : Rat) / 4403131709536112195469841)
def q11EdgeS000G014082P02LogP2 : Rat := ((102662987541791131170521494705586241945879841 : Rat) / 19387568851522405896197142406708031004842740565281)
def q11EdgeS000G014082P02LogP3 : Rat := ((1040209575821746539601161352582092351899597549874506296423981635889 : Rat) / 85366019180952930427326581099624036499441190353093760864843655771727190321)
def q11EdgeS000G014082P02LogP4 : Rat := ((10539689011005961005686715803393566350315177880713170433746082086914592792424035610185281 : Rat) / 375877825972521820762653822879389130249333370097316034480600233550717213725977079604618139422608961)
def q11EdgeS000G014082P02LogP5 : Rat := ((106791022723439802051241416887075324747113487344382531247545049870402430544026004303272828500964821590607213649 : Rat) / 1655039574451107278205015107157526501748727399659910725890764736493951962531767059820931539609020827607828662952837411845201)
def q11EdgeS000G014082P02LogP6 : Rat := ((1082035961631257863107756815498169919051642798994062474933013950208929024444053009090097493747831921496698508248380541859112572820321 : Rat) / 7287357230802823626673641112947986801663169810424849727075274304460502701420015446315761803667852950279300895677703557960747395751382790744956083041)
theorem q11EdgeS000G014082P02LogH6_exact : hsum (q11EdgeS000G014082P02LogY ^ 2) 6 0 = q11EdgeS000G014082P02LogH6 := by
  have hBridge1 : q11EdgeS000G014082P02LogY = N3.frac (-100659200023) (2098364055529) := rfl
  have hInt2 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100659200023 : Int) * (-100659200023 : Int) * (4403131709536112195469841 : Int) = (10132274549270323200529 : Int) * 2098364055529 * 2098364055529 := rfl
  have hBridge6 : (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) = N3.frac (10132274549270323200529) (4403131709536112195469841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P02LogY ^ 2) = (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) := pow_two q11EdgeS000G014082P02LogY
  have hBridge8 : (q11EdgeS000G014082P02LogY ^ 2) = N3.frac (10132274549270323200529) (4403131709536112195469841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G014082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G014082P02LogH5_exact : hsum (q11EdgeS000G014082P02LogY ^ 2) 5 1 = q11EdgeS000G014082P02LogH5 := by
  have hBridge1 : q11EdgeS000G014082P02LogY = N3.frac (-100659200023) (2098364055529) := rfl
  have hInt2 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100659200023 : Int) * (-100659200023 : Int) * (4403131709536112195469841 : Int) = (10132274549270323200529 : Int) * 2098364055529 * 2098364055529 := rfl
  have hBridge6 : (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) = N3.frac (10132274549270323200529) (4403131709536112195469841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P02LogY ^ 2) = (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) := pow_two q11EdgeS000G014082P02LogY
  have hBridge8 : (q11EdgeS000G014082P02LogY ^ 2) = N3.frac (10132274549270323200529) (4403131709536112195469841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10132274549270323200529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4403131709536112195469841 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G014082P02LogY ^ 2) * q11EdgeS000G014082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082P02LogY ^ 2) * q11EdgeS000G014082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082P02LogY ^ 2) * q11EdgeS000G014082P02LogH6)) = q11EdgeS000G014082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P02LogY ^ 2) 5 0 q11EdgeS000G014082P02LogH6 q11EdgeS000G014082P02LogH5 q11EdgeS000G014082P02LogH6_exact hBridge32
theorem q11EdgeS000G014082P02LogH4_exact : hsum (q11EdgeS000G014082P02LogY ^ 2) 4 2 = q11EdgeS000G014082P02LogH4 := by
  have hBridge1 : q11EdgeS000G014082P02LogY = N3.frac (-100659200023) (2098364055529) := rfl
  have hInt2 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100659200023 : Int) * (-100659200023 : Int) * (4403131709536112195469841 : Int) = (10132274549270323200529 : Int) * 2098364055529 * 2098364055529 := rfl
  have hBridge6 : (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) = N3.frac (10132274549270323200529) (4403131709536112195469841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P02LogY ^ 2) = (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) := pow_two q11EdgeS000G014082P02LogY
  have hBridge8 : (q11EdgeS000G014082P02LogY ^ 2) = N3.frac (10132274549270323200529) (4403131709536112195469841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P02LogH4 = N3.frac (48525639275840667058973012) (435910039244075107351514259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48434448804897234150168251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10132274549270323200529 : Int) * (1 : Int) * (48434448804897234150168251 : Int) = (10132274549270323200529 : Int) * 4403131709536112195469841 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G014082P02LogY ^ 2) * q11EdgeS000G014082P02LogH5) = N3.frac (10132274549270323200529) (48434448804897234150168251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48434448804897234150168251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (435910039244075107351514259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48434448804897234150168251 + (10132274549270323200529 : Int) * 9) * (435910039244075107351514259 : Int) = (48525639275840667058973012 : Int) * 9 * 48434448804897234150168251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082P02LogY ^ 2) * q11EdgeS000G014082P02LogH5)) = N3.frac (48525639275840667058973012) (435910039244075107351514259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (435910039244075107351514259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (435910039244075107351514259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48525639275840667058973012 : Int) * 435910039244075107351514259 = (48525639275840667058973012 : Int) * 435910039244075107351514259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082P02LogY ^ 2) * q11EdgeS000G014082P02LogH5)) = q11EdgeS000G014082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P02LogY ^ 2) 4 1 q11EdgeS000G014082P02LogH5 q11EdgeS000G014082P02LogH4 q11EdgeS000G014082P02LogH5_exact hBridge32
theorem q11EdgeS000G014082P02LogH3_exact : hsum (q11EdgeS000G014082P02LogY ^ 2) 3 3 = q11EdgeS000G014082P02LogH3 := by
  have hBridge1 : q11EdgeS000G014082P02LogY = N3.frac (-100659200023) (2098364055529) := rfl
  have hInt2 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100659200023 : Int) * (-100659200023 : Int) * (4403131709536112195469841 : Int) = (10132274549270323200529 : Int) * 2098364055529 * 2098364055529 := rfl
  have hBridge6 : (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) = N3.frac (10132274549270323200529) (4403131709536112195469841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P02LogY ^ 2) = (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) := pow_two q11EdgeS000G014082P02LogY
  have hBridge8 : (q11EdgeS000G014082P02LogY ^ 2) = N3.frac (10132274549270323200529) (4403131709536112195469841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P02LogH3 = N3.frac (274687291714209984748040018535708345971253291689465) (1919369316300718183723517098264095069479431315962819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P02LogH4 = N3.frac (48525639275840667058973012) (435910039244075107351514259) := rfl
  have hInt19 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (435910039244075107351514259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1919369316300718183723517098264095069479431315962819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10132274549270323200529 : Int) * (48525639275840667058973012 : Int) * (1919369316300718183723517098264095069479431315962819 : Int) = (491675099821672787537575926551907474191675123348 : Int) * 4403131709536112195469841 * 435910039244075107351514259 := rfl
  have hBridge23 : ((q11EdgeS000G014082P02LogY ^ 2) * q11EdgeS000G014082P02LogH4) = N3.frac (491675099821672787537575926551907474191675123348) (1919369316300718183723517098264095069479431315962819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1919369316300718183723517098264095069479431315962819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1919369316300718183723517098264095069479431315962819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1919369316300718183723517098264095069479431315962819 + (491675099821672787537575926551907474191675123348 : Int) * 7) * (1919369316300718183723517098264095069479431315962819 : Int) = (274687291714209984748040018535708345971253291689465 : Int) * 7 * 1919369316300718183723517098264095069479431315962819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082P02LogY ^ 2) * q11EdgeS000G014082P02LogH4)) = N3.frac (274687291714209984748040018535708345971253291689465) (1919369316300718183723517098264095069479431315962819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1919369316300718183723517098264095069479431315962819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1919369316300718183723517098264095069479431315962819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (274687291714209984748040018535708345971253291689465 : Int) * 1919369316300718183723517098264095069479431315962819 = (274687291714209984748040018535708345971253291689465 : Int) * 1919369316300718183723517098264095069479431315962819 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082P02LogY ^ 2) * q11EdgeS000G014082P02LogH4)) = q11EdgeS000G014082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P02LogY ^ 2) 3 2 q11EdgeS000G014082P02LogH4 q11EdgeS000G014082P02LogH3 q11EdgeS000G014082P02LogH4_exact hBridge32
theorem q11EdgeS000G014082P02LogH2_exact : hsum (q11EdgeS000G014082P02LogY ^ 2) 2 4 = q11EdgeS000G014082P02LogH2 := by
  have hBridge1 : q11EdgeS000G014082P02LogY = N3.frac (-100659200023) (2098364055529) := rfl
  have hInt2 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100659200023 : Int) * (-100659200023 : Int) * (4403131709536112195469841 : Int) = (10132274549270323200529 : Int) * 2098364055529 * 2098364055529 := rfl
  have hBridge6 : (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) = N3.frac (10132274549270323200529) (4403131709536112195469841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P02LogY ^ 2) = (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) := pow_two q11EdgeS000G014082P02LogY
  have hBridge8 : (q11EdgeS000G014082P02LogY ^ 2) = N3.frac (10132274549270323200529) (4403131709536112195469841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P02LogH2 = N3.frac (8465151934188559526095056890679323135319886652842145752838347459282950476704) (42256179494571700561526657644313898067223389224781411628097609607004959208895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P02LogH3 = N3.frac (274687291714209984748040018535708345971253291689465) (1919369316300718183723517098264095069479431315962819) := rfl
  have hInt19 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1919369316300718183723517098264095069479431315962819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8451235898914340112305331528862779613444677844956282325619521921400991841779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10132274549270323200529 : Int) * (274687291714209984748040018535708345971253291689465 : Int) * (8451235898914340112305331528862779613444677844956282325619521921400991841779 : Int) = (2783207054843882757945072363308704375041761577172685443765107576391726985 : Int) * 4403131709536112195469841 * 1919369316300718183723517098264095069479431315962819 := rfl
  have hBridge23 : ((q11EdgeS000G014082P02LogY ^ 2) * q11EdgeS000G014082P02LogH3) = N3.frac (2783207054843882757945072363308704375041761577172685443765107576391726985) (8451235898914340112305331528862779613444677844956282325619521921400991841779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8451235898914340112305331528862779613444677844956282325619521921400991841779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42256179494571700561526657644313898067223389224781411628097609607004959208895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8451235898914340112305331528862779613444677844956282325619521921400991841779 + (2783207054843882757945072363308704375041761577172685443765107576391726985 : Int) * 5) * (42256179494571700561526657644313898067223389224781411628097609607004959208895 : Int) = (8465151934188559526095056890679323135319886652842145752838347459282950476704 : Int) * 5 * 8451235898914340112305331528862779613444677844956282325619521921400991841779 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082P02LogY ^ 2) * q11EdgeS000G014082P02LogH3)) = N3.frac (8465151934188559526095056890679323135319886652842145752838347459282950476704) (42256179494571700561526657644313898067223389224781411628097609607004959208895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42256179494571700561526657644313898067223389224781411628097609607004959208895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42256179494571700561526657644313898067223389224781411628097609607004959208895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8465151934188559526095056890679323135319886652842145752838347459282950476704 : Int) * 42256179494571700561526657644313898067223389224781411628097609607004959208895 = (8465151934188559526095056890679323135319886652842145752838347459282950476704 : Int) * 42256179494571700561526657644313898067223389224781411628097609607004959208895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082P02LogY ^ 2) * q11EdgeS000G014082P02LogH3)) = q11EdgeS000G014082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P02LogY ^ 2) 2 3 q11EdgeS000G014082P02LogH3 q11EdgeS000G014082P02LogH2 q11EdgeS000G014082P02LogH3_exact hBridge32
theorem q11EdgeS000G014082P02LogH1_exact : hsum (q11EdgeS000G014082P02LogY ^ 2) 1 5 = q11EdgeS000G014082P02LogH1 := by
  have hBridge1 : q11EdgeS000G014082P02LogY = N3.frac (-100659200023) (2098364055529) := rfl
  have hInt2 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100659200023 : Int) * (-100659200023 : Int) * (4403131709536112195469841 : Int) = (10132274549270323200529 : Int) * 2098364055529 * 2098364055529 := rfl
  have hBridge6 : (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) = N3.frac (10132274549270323200529) (4403131709536112195469841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P02LogY ^ 2) = (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) := pow_two q11EdgeS000G014082P02LogY
  have hBridge8 : (q11EdgeS000G014082P02LogY ^ 2) = N3.frac (10132274549270323200529) (4403131709536112195469841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P02LogH1 = N3.frac (62105612528964585617454919327575013919536729406462246027947288766315378883962110214052753836265454981) (186059523856398301277513642325297619473420018198171437067897115607605020794358654404285979014191435695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P02LogH2 = N3.frac (8465151934188559526095056890679323135319886652842145752838347459282950476704) (42256179494571700561526657644313898067223389224781411628097609607004959208895) := rfl
  have hInt19 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42256179494571700561526657644313898067223389224781411628097609607004959208895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (186059523856398301277513642325297619473420018198171437067897115607605020794358654404285979014191435695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10132274549270323200529 : Int) * (8465151934188559526095056890679323135319886652842145752838347459282950476704 : Int) * (186059523856398301277513642325297619473420018198171437067897115607605020794358654404285979014191435695 : Int) = (85771243498485191617038552475807428396723340405100338648250230447038619175892079290760831534976416 : Int) * 4403131709536112195469841 * 42256179494571700561526657644313898067223389224781411628097609607004959208895 := rfl
  have hBridge23 : ((q11EdgeS000G014082P02LogY ^ 2) * q11EdgeS000G014082P02LogH2) = N3.frac (85771243498485191617038552475807428396723340405100338648250230447038619175892079290760831534976416) (186059523856398301277513642325297619473420018198171437067897115607605020794358654404285979014191435695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186059523856398301277513642325297619473420018198171437067897115607605020794358654404285979014191435695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (186059523856398301277513642325297619473420018198171437067897115607605020794358654404285979014191435695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 186059523856398301277513642325297619473420018198171437067897115607605020794358654404285979014191435695 + (85771243498485191617038552475807428396723340405100338648250230447038619175892079290760831534976416 : Int) * 3) * (186059523856398301277513642325297619473420018198171437067897115607605020794358654404285979014191435695 : Int) = (62105612528964585617454919327575013919536729406462246027947288766315378883962110214052753836265454981 : Int) * 3 * 186059523856398301277513642325297619473420018198171437067897115607605020794358654404285979014191435695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082P02LogY ^ 2) * q11EdgeS000G014082P02LogH2)) = N3.frac (62105612528964585617454919327575013919536729406462246027947288766315378883962110214052753836265454981) (186059523856398301277513642325297619473420018198171437067897115607605020794358654404285979014191435695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (186059523856398301277513642325297619473420018198171437067897115607605020794358654404285979014191435695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (186059523856398301277513642325297619473420018198171437067897115607605020794358654404285979014191435695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62105612528964585617454919327575013919536729406462246027947288766315378883962110214052753836265454981 : Int) * 186059523856398301277513642325297619473420018198171437067897115607605020794358654404285979014191435695 = (62105612528964585617454919327575013919536729406462246027947288766315378883962110214052753836265454981 : Int) * 186059523856398301277513642325297619473420018198171437067897115607605020794358654404285979014191435695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082P02LogY ^ 2) * q11EdgeS000G014082P02LogH2)) = q11EdgeS000G014082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P02LogY ^ 2) 1 4 q11EdgeS000G014082P02LogH2 q11EdgeS000G014082P02LogH1 q11EdgeS000G014082P02LogH2_exact hBridge32
theorem q11EdgeS000G014082P02LogH0_exact : hsum (q11EdgeS000G014082P02LogY ^ 2) 0 6 = q11EdgeS000G014082P02LogH0 := by
  have hBridge1 : q11EdgeS000G014082P02LogY = N3.frac (-100659200023) (2098364055529) := rfl
  have hInt2 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100659200023 : Int) * (-100659200023 : Int) * (4403131709536112195469841 : Int) = (10132274549270323200529 : Int) * 2098364055529 * 2098364055529 := rfl
  have hBridge6 : (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) = N3.frac (10132274549270323200529) (4403131709536112195469841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P02LogY ^ 2) = (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) := pow_two q11EdgeS000G014082P02LogY
  have hBridge8 : (q11EdgeS000G014082P02LogY ^ 2) = N3.frac (10132274549270323200529) (4403131709536112195469841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P02LogH0 = N3.frac (819873860470492174695606191640731861528485311147218667501061015126068192903877374466149797668045295630276145200842823148259444) (819244589353298102711482478042975618365620062831655809315928544564506221453224694611361112106465309665875188161654518863374495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P02LogH1 = N3.frac (62105612528964585617454919327575013919536729406462246027947288766315378883962110214052753836265454981) (186059523856398301277513642325297619473420018198171437067897115607605020794358654404285979014191435695) := rfl
  have hInt19 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (186059523856398301277513642325297619473420018198171437067897115607605020794358654404285979014191435695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (819244589353298102711482478042975618365620062831655809315928544564506221453224694611361112106465309665875188161654518863374495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10132274549270323200529 : Int) * (62105612528964585617454919327575013919536729406462246027947288766315378883962110214052753836265454981 : Int) * (819244589353298102711482478042975618365620062831655809315928544564506221453224694611361112106465309665875188161654518863374495 : Int) = (629271117194071984123713597756243162865248315562858185132470561561971450652679854788685561579985964400957039188304284884949 : Int) * 4403131709536112195469841 * 186059523856398301277513642325297619473420018198171437067897115607605020794358654404285979014191435695 := rfl
  have hBridge23 : ((q11EdgeS000G014082P02LogY ^ 2) * q11EdgeS000G014082P02LogH1) = N3.frac (629271117194071984123713597756243162865248315562858185132470561561971450652679854788685561579985964400957039188304284884949) (819244589353298102711482478042975618365620062831655809315928544564506221453224694611361112106465309665875188161654518863374495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (819244589353298102711482478042975618365620062831655809315928544564506221453224694611361112106465309665875188161654518863374495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (819244589353298102711482478042975618365620062831655809315928544564506221453224694611361112106465309665875188161654518863374495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 819244589353298102711482478042975618365620062831655809315928544564506221453224694611361112106465309665875188161654518863374495 + (629271117194071984123713597756243162865248315562858185132470561561971450652679854788685561579985964400957039188304284884949 : Int) * 1) * (819244589353298102711482478042975618365620062831655809315928544564506221453224694611361112106465309665875188161654518863374495 : Int) = (819873860470492174695606191640731861528485311147218667501061015126068192903877374466149797668045295630276145200842823148259444 : Int) * 1 * 819244589353298102711482478042975618365620062831655809315928544564506221453224694611361112106465309665875188161654518863374495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082P02LogY ^ 2) * q11EdgeS000G014082P02LogH1)) = N3.frac (819873860470492174695606191640731861528485311147218667501061015126068192903877374466149797668045295630276145200842823148259444) (819244589353298102711482478042975618365620062831655809315928544564506221453224694611361112106465309665875188161654518863374495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (819244589353298102711482478042975618365620062831655809315928544564506221453224694611361112106465309665875188161654518863374495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (819244589353298102711482478042975618365620062831655809315928544564506221453224694611361112106465309665875188161654518863374495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (819873860470492174695606191640731861528485311147218667501061015126068192903877374466149797668045295630276145200842823148259444 : Int) * 819244589353298102711482478042975618365620062831655809315928544564506221453224694611361112106465309665875188161654518863374495 = (819873860470492174695606191640731861528485311147218667501061015126068192903877374466149797668045295630276145200842823148259444 : Int) * 819244589353298102711482478042975618365620062831655809315928544564506221453224694611361112106465309665875188161654518863374495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082P02LogY ^ 2) * q11EdgeS000G014082P02LogH1)) = q11EdgeS000G014082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P02LogY ^ 2) 0 5 q11EdgeS000G014082P02LogH1 q11EdgeS000G014082P02LogH0 q11EdgeS000G014082P02LogH1_exact hBridge32
theorem q11EdgeS000G014082P02LogP0_exact : (q11EdgeS000G014082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G014082P02LogP0 := by
  have hBridge1 : q11EdgeS000G014082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G014082P02LogP1_exact : (q11EdgeS000G014082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G014082P02LogP1 := by
  have hBridge1 : q11EdgeS000G014082P02LogP1 = N3.frac (10132274549270323200529) (4403131709536112195469841) := rfl
  have hBridge2 : q11EdgeS000G014082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082P02LogY = N3.frac (-100659200023) (2098364055529) := rfl
  have hInt4 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100659200023 : Int) * (-100659200023 : Int) * (4403131709536112195469841 : Int) = (10132274549270323200529 : Int) * 2098364055529 * 2098364055529 := rfl
  have hBridge8 : (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) = N3.frac (10132274549270323200529) (4403131709536112195469841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P02LogY ^ 2) = (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) := pow_two q11EdgeS000G014082P02LogY
  have hBridge10 : (q11EdgeS000G014082P02LogY ^ 2) = N3.frac (10132274549270323200529) (4403131709536112195469841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10132274549270323200529 : Int) * (4403131709536112195469841 : Int) = (10132274549270323200529 : Int) * 1 * 4403131709536112195469841 := rfl
  have hBridge15 : (q11EdgeS000G014082P02LogP0 * (q11EdgeS000G014082P02LogY ^ 2)) = N3.frac (10132274549270323200529) (4403131709536112195469841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10132274549270323200529 : Int) * 4403131709536112195469841 = (10132274549270323200529 : Int) * 4403131709536112195469841 := rfl
  have hBridge19 : (q11EdgeS000G014082P02LogP0 * (q11EdgeS000G014082P02LogY ^ 2)) = q11EdgeS000G014082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P02LogY ^ 2) 0 q11EdgeS000G014082P02LogP0 q11EdgeS000G014082P02LogP1 q11EdgeS000G014082P02LogP0_exact hBridge19
theorem q11EdgeS000G014082P02LogP2_exact : (q11EdgeS000G014082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G014082P02LogP2 := by
  have hBridge1 : q11EdgeS000G014082P02LogP2 = N3.frac (102662987541791131170521494705586241945879841) (19387568851522405896197142406708031004842740565281) := rfl
  have hBridge2 : q11EdgeS000G014082P02LogP1 = N3.frac (10132274549270323200529) (4403131709536112195469841) := rfl
  have hBridge3 : q11EdgeS000G014082P02LogY = N3.frac (-100659200023) (2098364055529) := rfl
  have hInt4 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100659200023 : Int) * (-100659200023 : Int) * (4403131709536112195469841 : Int) = (10132274549270323200529 : Int) * 2098364055529 * 2098364055529 := rfl
  have hBridge8 : (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) = N3.frac (10132274549270323200529) (4403131709536112195469841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P02LogY ^ 2) = (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) := pow_two q11EdgeS000G014082P02LogY
  have hBridge10 : (q11EdgeS000G014082P02LogY ^ 2) = N3.frac (10132274549270323200529) (4403131709536112195469841) := hBridge9.trans hBridge8
  have hInt11 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19387568851522405896197142406708031004842740565281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10132274549270323200529 : Int) * (10132274549270323200529 : Int) * (19387568851522405896197142406708031004842740565281 : Int) = (102662987541791131170521494705586241945879841 : Int) * 4403131709536112195469841 * 4403131709536112195469841 := rfl
  have hBridge15 : (q11EdgeS000G014082P02LogP1 * (q11EdgeS000G014082P02LogY ^ 2)) = N3.frac (102662987541791131170521494705586241945879841) (19387568851522405896197142406708031004842740565281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19387568851522405896197142406708031004842740565281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19387568851522405896197142406708031004842740565281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102662987541791131170521494705586241945879841 : Int) * 19387568851522405896197142406708031004842740565281 = (102662987541791131170521494705586241945879841 : Int) * 19387568851522405896197142406708031004842740565281 := rfl
  have hBridge19 : (q11EdgeS000G014082P02LogP1 * (q11EdgeS000G014082P02LogY ^ 2)) = q11EdgeS000G014082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P02LogY ^ 2) 1 q11EdgeS000G014082P02LogP1 q11EdgeS000G014082P02LogP2 q11EdgeS000G014082P02LogP1_exact hBridge19
theorem q11EdgeS000G014082P02LogP3_exact : (q11EdgeS000G014082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G014082P02LogP3 := by
  have hBridge1 : q11EdgeS000G014082P02LogP3 = N3.frac (1040209575821746539601161352582092351899597549874506296423981635889) (85366019180952930427326581099624036499441190353093760864843655771727190321) := rfl
  have hBridge2 : q11EdgeS000G014082P02LogP2 = N3.frac (102662987541791131170521494705586241945879841) (19387568851522405896197142406708031004842740565281) := rfl
  have hBridge3 : q11EdgeS000G014082P02LogY = N3.frac (-100659200023) (2098364055529) := rfl
  have hInt4 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100659200023 : Int) * (-100659200023 : Int) * (4403131709536112195469841 : Int) = (10132274549270323200529 : Int) * 2098364055529 * 2098364055529 := rfl
  have hBridge8 : (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) = N3.frac (10132274549270323200529) (4403131709536112195469841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P02LogY ^ 2) = (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) := pow_two q11EdgeS000G014082P02LogY
  have hBridge10 : (q11EdgeS000G014082P02LogY ^ 2) = N3.frac (10132274549270323200529) (4403131709536112195469841) := hBridge9.trans hBridge8
  have hInt11 : (19387568851522405896197142406708031004842740565281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85366019180952930427326581099624036499441190353093760864843655771727190321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102662987541791131170521494705586241945879841 : Int) * (10132274549270323200529 : Int) * (85366019180952930427326581099624036499441190353093760864843655771727190321 : Int) = (1040209575821746539601161352582092351899597549874506296423981635889 : Int) * 19387568851522405896197142406708031004842740565281 * 4403131709536112195469841 := rfl
  have hBridge15 : (q11EdgeS000G014082P02LogP2 * (q11EdgeS000G014082P02LogY ^ 2)) = N3.frac (1040209575821746539601161352582092351899597549874506296423981635889) (85366019180952930427326581099624036499441190353093760864843655771727190321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85366019180952930427326581099624036499441190353093760864843655771727190321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85366019180952930427326581099624036499441190353093760864843655771727190321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1040209575821746539601161352582092351899597549874506296423981635889 : Int) * 85366019180952930427326581099624036499441190353093760864843655771727190321 = (1040209575821746539601161352582092351899597549874506296423981635889 : Int) * 85366019180952930427326581099624036499441190353093760864843655771727190321 := rfl
  have hBridge19 : (q11EdgeS000G014082P02LogP2 * (q11EdgeS000G014082P02LogY ^ 2)) = q11EdgeS000G014082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P02LogY ^ 2) 2 q11EdgeS000G014082P02LogP2 q11EdgeS000G014082P02LogP3 q11EdgeS000G014082P02LogP2_exact hBridge19
theorem q11EdgeS000G014082P02LogP4_exact : (q11EdgeS000G014082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G014082P02LogP4 := by
  have hBridge1 : q11EdgeS000G014082P02LogP4 = N3.frac (10539689011005961005686715803393566350315177880713170433746082086914592792424035610185281) (375877825972521820762653822879389130249333370097316034480600233550717213725977079604618139422608961) := rfl
  have hBridge2 : q11EdgeS000G014082P02LogP3 = N3.frac (1040209575821746539601161352582092351899597549874506296423981635889) (85366019180952930427326581099624036499441190353093760864843655771727190321) := rfl
  have hBridge3 : q11EdgeS000G014082P02LogY = N3.frac (-100659200023) (2098364055529) := rfl
  have hInt4 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100659200023 : Int) * (-100659200023 : Int) * (4403131709536112195469841 : Int) = (10132274549270323200529 : Int) * 2098364055529 * 2098364055529 := rfl
  have hBridge8 : (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) = N3.frac (10132274549270323200529) (4403131709536112195469841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P02LogY ^ 2) = (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) := pow_two q11EdgeS000G014082P02LogY
  have hBridge10 : (q11EdgeS000G014082P02LogY ^ 2) = N3.frac (10132274549270323200529) (4403131709536112195469841) := hBridge9.trans hBridge8
  have hInt11 : (85366019180952930427326581099624036499441190353093760864843655771727190321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (375877825972521820762653822879389130249333370097316034480600233550717213725977079604618139422608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1040209575821746539601161352582092351899597549874506296423981635889 : Int) * (10132274549270323200529 : Int) * (375877825972521820762653822879389130249333370097316034480600233550717213725977079604618139422608961 : Int) = (10539689011005961005686715803393566350315177880713170433746082086914592792424035610185281 : Int) * 85366019180952930427326581099624036499441190353093760864843655771727190321 * 4403131709536112195469841 := rfl
  have hBridge15 : (q11EdgeS000G014082P02LogP3 * (q11EdgeS000G014082P02LogY ^ 2)) = N3.frac (10539689011005961005686715803393566350315177880713170433746082086914592792424035610185281) (375877825972521820762653822879389130249333370097316034480600233550717213725977079604618139422608961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (375877825972521820762653822879389130249333370097316034480600233550717213725977079604618139422608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (375877825972521820762653822879389130249333370097316034480600233550717213725977079604618139422608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10539689011005961005686715803393566350315177880713170433746082086914592792424035610185281 : Int) * 375877825972521820762653822879389130249333370097316034480600233550717213725977079604618139422608961 = (10539689011005961005686715803393566350315177880713170433746082086914592792424035610185281 : Int) * 375877825972521820762653822879389130249333370097316034480600233550717213725977079604618139422608961 := rfl
  have hBridge19 : (q11EdgeS000G014082P02LogP3 * (q11EdgeS000G014082P02LogY ^ 2)) = q11EdgeS000G014082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P02LogY ^ 2) 3 q11EdgeS000G014082P02LogP3 q11EdgeS000G014082P02LogP4 q11EdgeS000G014082P02LogP3_exact hBridge19
theorem q11EdgeS000G014082P02LogP5_exact : (q11EdgeS000G014082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G014082P02LogP5 := by
  have hBridge1 : q11EdgeS000G014082P02LogP5 = N3.frac (106791022723439802051241416887075324747113487344382531247545049870402430544026004303272828500964821590607213649) (1655039574451107278205015107157526501748727399659910725890764736493951962531767059820931539609020827607828662952837411845201) := rfl
  have hBridge2 : q11EdgeS000G014082P02LogP4 = N3.frac (10539689011005961005686715803393566350315177880713170433746082086914592792424035610185281) (375877825972521820762653822879389130249333370097316034480600233550717213725977079604618139422608961) := rfl
  have hBridge3 : q11EdgeS000G014082P02LogY = N3.frac (-100659200023) (2098364055529) := rfl
  have hInt4 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100659200023 : Int) * (-100659200023 : Int) * (4403131709536112195469841 : Int) = (10132274549270323200529 : Int) * 2098364055529 * 2098364055529 := rfl
  have hBridge8 : (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) = N3.frac (10132274549270323200529) (4403131709536112195469841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P02LogY ^ 2) = (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) := pow_two q11EdgeS000G014082P02LogY
  have hBridge10 : (q11EdgeS000G014082P02LogY ^ 2) = N3.frac (10132274549270323200529) (4403131709536112195469841) := hBridge9.trans hBridge8
  have hInt11 : (375877825972521820762653822879389130249333370097316034480600233550717213725977079604618139422608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1655039574451107278205015107157526501748727399659910725890764736493951962531767059820931539609020827607828662952837411845201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10539689011005961005686715803393566350315177880713170433746082086914592792424035610185281 : Int) * (10132274549270323200529 : Int) * (1655039574451107278205015107157526501748727399659910725890764736493951962531767059820931539609020827607828662952837411845201 : Int) = (106791022723439802051241416887075324747113487344382531247545049870402430544026004303272828500964821590607213649 : Int) * 375877825972521820762653822879389130249333370097316034480600233550717213725977079604618139422608961 * 4403131709536112195469841 := rfl
  have hBridge15 : (q11EdgeS000G014082P02LogP4 * (q11EdgeS000G014082P02LogY ^ 2)) = N3.frac (106791022723439802051241416887075324747113487344382531247545049870402430544026004303272828500964821590607213649) (1655039574451107278205015107157526501748727399659910725890764736493951962531767059820931539609020827607828662952837411845201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1655039574451107278205015107157526501748727399659910725890764736493951962531767059820931539609020827607828662952837411845201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1655039574451107278205015107157526501748727399659910725890764736493951962531767059820931539609020827607828662952837411845201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106791022723439802051241416887075324747113487344382531247545049870402430544026004303272828500964821590607213649 : Int) * 1655039574451107278205015107157526501748727399659910725890764736493951962531767059820931539609020827607828662952837411845201 = (106791022723439802051241416887075324747113487344382531247545049870402430544026004303272828500964821590607213649 : Int) * 1655039574451107278205015107157526501748727399659910725890764736493951962531767059820931539609020827607828662952837411845201 := rfl
  have hBridge19 : (q11EdgeS000G014082P02LogP4 * (q11EdgeS000G014082P02LogY ^ 2)) = q11EdgeS000G014082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P02LogY ^ 2) 4 q11EdgeS000G014082P02LogP4 q11EdgeS000G014082P02LogP5 q11EdgeS000G014082P02LogP4_exact hBridge19
theorem q11EdgeS000G014082P02LogP6_exact : (q11EdgeS000G014082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G014082P02LogP6 := by
  have hBridge1 : q11EdgeS000G014082P02LogP6 = N3.frac (1082035961631257863107756815498169919051642798994062474933013950208929024444053009090097493747831921496698508248380541859112572820321) (7287357230802823626673641112947986801663169810424849727075274304460502701420015446315761803667852950279300895677703557960747395751382790744956083041) := rfl
  have hBridge2 : q11EdgeS000G014082P02LogP5 = N3.frac (106791022723439802051241416887075324747113487344382531247545049870402430544026004303272828500964821590607213649) (1655039574451107278205015107157526501748727399659910725890764736493951962531767059820931539609020827607828662952837411845201) := rfl
  have hBridge3 : q11EdgeS000G014082P02LogY = N3.frac (-100659200023) (2098364055529) := rfl
  have hInt4 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100659200023 : Int) * (-100659200023 : Int) * (4403131709536112195469841 : Int) = (10132274549270323200529 : Int) * 2098364055529 * 2098364055529 := rfl
  have hBridge8 : (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) = N3.frac (10132274549270323200529) (4403131709536112195469841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P02LogY ^ 2) = (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) := pow_two q11EdgeS000G014082P02LogY
  have hBridge10 : (q11EdgeS000G014082P02LogY ^ 2) = N3.frac (10132274549270323200529) (4403131709536112195469841) := hBridge9.trans hBridge8
  have hInt11 : (1655039574451107278205015107157526501748727399659910725890764736493951962531767059820931539609020827607828662952837411845201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7287357230802823626673641112947986801663169810424849727075274304460502701420015446315761803667852950279300895677703557960747395751382790744956083041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106791022723439802051241416887075324747113487344382531247545049870402430544026004303272828500964821590607213649 : Int) * (10132274549270323200529 : Int) * (7287357230802823626673641112947986801663169810424849727075274304460502701420015446315761803667852950279300895677703557960747395751382790744956083041 : Int) = (1082035961631257863107756815498169919051642798994062474933013950208929024444053009090097493747831921496698508248380541859112572820321 : Int) * 1655039574451107278205015107157526501748727399659910725890764736493951962531767059820931539609020827607828662952837411845201 * 4403131709536112195469841 := rfl
  have hBridge15 : (q11EdgeS000G014082P02LogP5 * (q11EdgeS000G014082P02LogY ^ 2)) = N3.frac (1082035961631257863107756815498169919051642798994062474933013950208929024444053009090097493747831921496698508248380541859112572820321) (7287357230802823626673641112947986801663169810424849727075274304460502701420015446315761803667852950279300895677703557960747395751382790744956083041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7287357230802823626673641112947986801663169810424849727075274304460502701420015446315761803667852950279300895677703557960747395751382790744956083041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7287357230802823626673641112947986801663169810424849727075274304460502701420015446315761803667852950279300895677703557960747395751382790744956083041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1082035961631257863107756815498169919051642798994062474933013950208929024444053009090097493747831921496698508248380541859112572820321 : Int) * 7287357230802823626673641112947986801663169810424849727075274304460502701420015446315761803667852950279300895677703557960747395751382790744956083041 = (1082035961631257863107756815498169919051642798994062474933013950208929024444053009090097493747831921496698508248380541859112572820321 : Int) * 7287357230802823626673641112947986801663169810424849727075274304460502701420015446315761803667852950279300895677703557960747395751382790744956083041 := rfl
  have hBridge19 : (q11EdgeS000G014082P02LogP5 * (q11EdgeS000G014082P02LogY ^ 2)) = q11EdgeS000G014082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P02LogY ^ 2) 5 q11EdgeS000G014082P02LogP5 q11EdgeS000G014082P02LogP6 q11EdgeS000G014082P02LogP5_exact hBridge19
def q11EdgeS000G014082P02LogPositive : QI := ⟨((1418677888857 : Rat) / 1099511627776), ((1418677888859 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G014082P02LogPositive_exact : logPos q11EdgeS000G014082P02LogArgument q11EdgeS000G014082P02LogK = q11EdgeS000G014082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G014082P02LogArgument q11EdgeS000G014082P02LogK q11EdgeS000G014082P02LogDown q11EdgeS000G014082P02LogUp q11EdgeS000G014082P02LogY q11EdgeS000G014082P02LogH0 q11EdgeS000G014082P02LogP6 q11EdgeS000G014082P02LogPositive
    q11EdgeS000G014082P02LogDown_exact q11EdgeS000G014082P02LogUp_exact q11EdgeS000G014082P02LogY_exact q11EdgeS000G014082P02LogH0_exact q11EdgeS000G014082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P02LogDown = N3.frac (998852427753) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G014082P02LogUp = N3.frac (499426213877) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G014082P02LogY = N3.frac (-100659200023) (2098364055529) := rfl
  have hBridge7 : q11EdgeS000G014082P02LogH0 = N3.frac (819873860470492174695606191640731861528485311147218667501061015126068192903877374466149797668045295630276145200842823148259444) (819244589353298102711482478042975618365620062831655809315928544564506221453224694611361112106465309665875188161654518863374495) := rfl
  have hBridge8 : q11EdgeS000G014082P02LogP6 = N3.frac (1082035961631257863107756815498169919051642798994062474933013950208929024444053009090097493747831921496698508248380541859112572820321) (7287357230802823626673641112947986801663169810424849727075274304460502701420015446315761803667852950279300895677703557960747395751382790744956083041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (998852427753 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998852427752 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G014082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2098364055529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2098364055528 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-100659200023 : Int) * 1 < (0 : Int) * 2098364055529 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100659200022 rfl
  have hBridge16 : q11EdgeS000G014082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G014082P02LogY) = N3.frac (100659200023) (2098364055529) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-100659200023) (2098364055529))
  have hInt18 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (819244589353298102711482478042975618365620062831655809315928544564506221453224694611361112106465309665875188161654518863374495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1719073398985576822197367564022081013704549089748201079638424519990751683995940354159588215718442167211636703768025346248739736790502332855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-100659200023 : Int) * (819873860470492174695606191640731861528485311147218667501061015126068192903877374466149797668045295630276145200842823148259444 : Int) * (1719073398985576822197367564022081013704549089748201079638424519990751683995940354159588215718442167211636703768025346248739736790502332855 : Int) = (-82527846914728464701941282783601699003704941446985275452108830286302326791049541848652245326148750368272134354497029243464661957894767212 : Int) * 2098364055529 * 819244589353298102711482478042975618365620062831655809315928544564506221453224694611361112106465309665875188161654518863374495 := rfl
  have hBridge22 : (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogH0) = N3.frac (-82527846914728464701941282783601699003704941446985275452108830286302326791049541848652245326148750368272134354497029243464661957894767212) (1719073398985576822197367564022081013704549089748201079638424519990751683995940354159588215718442167211636703768025346248739736790502332855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1719073398985576822197367564022081013704549089748201079638424519990751683995940354159588215718442167211636703768025346248739736790502332855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1719073398985576822197367564022081013704549089748201079638424519990751683995940354159588215718442167211636703768025346248739736790502332855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-82527846914728464701941282783601699003704941446985275452108830286302326791049541848652245326148750368272134354497029243464661957894767212 : Int) * (1719073398985576822197367564022081013704549089748201079638424519990751683995940354159588215718442167211636703768025346248739736790502332855 : Int) = (-165055693829456929403882565567203398007409882893970550904217660572604653582099083697304490652297500736544268708994058486929323915789534424 : Int) * 1 * 1719073398985576822197367564022081013704549089748201079638424519990751683995940354159588215718442167211636703768025346248739736790502332855 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogH0)) = N3.frac (-165055693829456929403882565567203398007409882893970550904217660572604653582099083697304490652297500736544268708994058486929323915789534424) (1719073398985576822197367564022081013704549089748201079638424519990751683995940354159588215718442167211636703768025346248739736790502332855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7287357230802823626673641112947986801663169810424849727075274304460502701420015446315761803667852950279300895677703557960747395751382790744956083041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15291528472915995865811401425890606737973894765636485775786061385367865142949763799144964919859627784032081420717148184783946618340796736997284013510911259183689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100659200023 : Int) * (1082035961631257863107756815498169919051642798994062474933013950208929024444053009090097493747831921496698508248380541859112572820321 : Int) * (15291528472915995865811401425890606737973894765636485775786061385367865142949763799144964919859627784032081420717148184783946618340796736997284013510911259183689 : Int) = (108916874293919938611655245694071792272261030970690917853640674740329949312124188214815160851734005308520608675899452328817536752794844778067383 : Int) * 2098364055529 * 7287357230802823626673641112947986801663169810424849727075274304460502701420015446315761803667852950279300895677703557960747395751382790744956083041 := rfl
  have hBridge32 : ((-q11EdgeS000G014082P02LogY) * q11EdgeS000G014082P02LogP6) = N3.frac (108916874293919938611655245694071792272261030970690917853640674740329949312124188214815160851734005308520608675899452328817536752794844778067383) (15291528472915995865811401425890606737973894765636485775786061385367865142949763799144964919859627784032081420717148184783946618340796736997284013510911259183689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2098364055529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-100659200023 : Int) * (-100659200023 : Int) * (4403131709536112195469841 : Int) = (10132274549270323200529 : Int) * 2098364055529 * 2098364055529 := rfl
  have hBridge37 : (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) = N3.frac (10132274549270323200529) (4403131709536112195469841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G014082P02LogY ^ 2) = (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogY) := pow_two q11EdgeS000G014082P02LogY
  have hBridge39 : (q11EdgeS000G014082P02LogY ^ 2) = N3.frac (10132274549270323200529) (4403131709536112195469841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4403131709536112195469841 - (10132274549270323200529 : Int) * 1) * (4403131709536112195469841 : Int) = (4392999434986841872269312 : Int) * 1 * 4403131709536112195469841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G014082P02LogY ^ 2)) = N3.frac (4392999434986841872269312) (4403131709536112195469841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15291528472915995865811401425890606737973894765636485775786061385367865142949763799144964919859627784032081420717148184783946618340796736997284013510911259183689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4403131709536112195469841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15256340344332421748888587823199243802419147726850165870657773994933667269952870773677345685542812230566884267945443828757203186534777103740932917251553674395648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4392999434986841872269312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (108916874293919938611655245694071792272261030970690917853640674740329949312124188214815160851734005308520608675899452328817536752794844778067383 : Int) * 4403131709536112195469841 * (15256340344332421748888587823199243802419147726850165870657773994933667269952870773677345685542812230566884267945443828757203186534777103740932917251553674395648 : Int) = (108916874293919938611655245694071792272261030970690917853640674740329949312124188214815160851734005308520608675899452328817536752794844778067383 : Int) * 15291528472915995865811401425890606737973894765636485775786061385367865142949763799144964919859627784032081420717148184783946618340796736997284013510911259183689 * (4392999434986841872269312 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G014082P02LogY) * q11EdgeS000G014082P02LogP6) / ((1 : Rat) - (q11EdgeS000G014082P02LogY ^ 2))) = N3.frac (108916874293919938611655245694071792272261030970690917853640674740329949312124188214815160851734005308520608675899452328817536752794844778067383) (15256340344332421748888587823199243802419147726850165870657773994933667269952870773677345685542812230566884267945443828757203186534777103740932917251553674395648) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15256340344332421748888587823199243802419147726850165870657773994933667269952870773677345685542812230566884267945443828757203186534777103740932917251553674395648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7628170172166210874444293911599621901209573863425082935328886997466833634976435386838672842771406115283442133972721914378601593267388551870466458625776837197824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (108916874293919938611655245694071792272261030970690917853640674740329949312124188214815160851734005308520608675899452328817536752794844778067383 : Int) * (7628170172166210874444293911599621901209573863425082935328886997466833634976435386838672842771406115283442133972721914378601593267388551870466458625776837197824 : Int) = (108916874293919938611655245694071792272261030970690917853640674740329949312124188214815160851734005308520608675899452328817536752794844778067383 : Int) * 1 * 15256340344332421748888587823199243802419147726850165870657773994933667269952870773677345685542812230566884267945443828757203186534777103740932917251553674395648 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G014082P02LogY) * q11EdgeS000G014082P02LogP6) / ((1 : Rat) - (q11EdgeS000G014082P02LogY ^ 2)))) = N3.frac (108916874293919938611655245694071792272261030970690917853640674740329949312124188214815160851734005308520608675899452328817536752794844778067383) (7628170172166210874444293911599621901209573863425082935328886997466833634976435386838672842771406115283442133972721914378601593267388551870466458625776837197824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G014082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G014082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G014082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G014082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((499426213877 : Int) * 1099511627776 - (998852427753 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G014082P02LogUp - q11EdgeS000G014082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998852427753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (998852427753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (998852427753 : Int) = (1 : Int) * 1099511627776 * (998852427753 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G014082P02LogUp - q11EdgeS000G014082P02LogDown) / q11EdgeS000G014082P02LogDown) = N3.frac (1) (998852427753) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1719073398985576822197367564022081013704549089748201079638424519990751683995940354159588215718442167211636703768025346248739736790502332855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7628170172166210874444293911599621901209573863425082935328886997466833634976435386838672842771406115283442133972721914378601593267388551870466458625776837197824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1258648078407424794283308495413937613699579687465138684329266354582027549771111838828381019057282009021767952105499115872469262889119111058626965673253178137640960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-165055693829456929403882565567203398007409882893970550904217660572604653582099083697304490652297500736544268708994058486929323915789534424 : Int) * 7628170172166210874444293911599621901209573863425082935328886997466833634976435386838672842771406115283442133972721914378601593267388551870466458625776837197824 - (108916874293919938611655245694071792272261030970690917853640674740329949312124188214815160851734005308520608675899452328817536752794844778067383 : Int) * 1719073398985576822197367564022081013704549089748201079638424519990751683995940354159588215718442167211636703768025346248739736790502332855) * (1258648078407424794283308495413937613699579687465138684329266354582027549771111838828381019057282009021767952105499115872469262889119111058626965673253178137640960 : Int) = (-120848261622360926858951870482138276932040290847120230317312546406899246676040295833637757279163742923378505414257389089976822584866553890183487645715673851584243 : Int) * 1719073398985576822197367564022081013704549089748201079638424519990751683995940354159588215718442167211636703768025346248739736790502332855 * 7628170172166210874444293911599621901209573863425082935328886997466833634976435386838672842771406115283442133972721914378601593267388551870466458625776837197824 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082P02LogY) * q11EdgeS000G014082P02LogP6) / ((1 : Rat) - (q11EdgeS000G014082P02LogY ^ 2))))) = N3.frac (-120848261622360926858951870482138276932040290847120230317312546406899246676040295833637757279163742923378505414257389089976822584866553890183487645715673851584243) (1258648078407424794283308495413937613699579687465138684329266354582027549771111838828381019057282009021767952105499115872469262889119111058626965673253178137640960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G014082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1258648078407424794283308495413937613699579687465138684329266354582027549771111838828381019057282009021767952105499115872469262889119111058626965673253178137640960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (120034034577124099186259126225847016687353104349626415665556559999659304597006973154867269426086617376496119700002585971114088333999549013006874625516240896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-120848261622360926858951870482138276932040290847120230317312546406899246676040295833637757279163742923378505414257389089976822584866553890183487645715673851584243 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1258648078407424794283308495413937613699579687465138684329266354582027549771111838828381019057282009021767952105499115872469262889119111058626965673253178137640960) * (120034034577124099186259126225847016687353104349626415665556559999659304597006973154867269426086617376496119700002585971114088333999549013006874625516240896000000000000000000000 : Int) = (154877516947578241634566769113592033269652348466020179438323999203020131968150467051599791489862261969315206546381820973319060703328709581293500539742520837295713487577969963389 : Int) * 1258648078407424794283308495413937613699579687465138684329266354582027549771111838828381019057282009021767952105499115872469262889119111058626965673253178137640960 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082P02LogY) * q11EdgeS000G014082P02LogP6) / ((1 : Rat) - (q11EdgeS000G014082P02LogY ^ 2))))) + ((q11EdgeS000G014082P02LogK : Rat) * L2.lo)) = N3.frac (154877516947578241634566769113592033269652348466020179438323999203020131968150467051599791489862261969315206546381820973319060703328709581293500539742520837295713487577969963389) (120034034577124099186259126225847016687353104349626415665556559999659304597006973154867269426086617376496119700002585971114088333999549013006874625516240896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1719073398985576822197367564022081013704549089748201079638424519990751683995940354159588215718442167211636703768025346248739736790502332855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7628170172166210874444293911599621901209573863425082935328886997466833634976435386838672842771406115283442133972721914378601593267388551870466458625776837197824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1258648078407424794283308495413937613699579687465138684329266354582027549771111838828381019057282009021767952105499115872469262889119111058626965673253178137640960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-165055693829456929403882565567203398007409882893970550904217660572604653582099083697304490652297500736544268708994058486929323915789534424 : Int) * 7628170172166210874444293911599621901209573863425082935328886997466833634976435386838672842771406115283442133972721914378601593267388551870466458625776837197824 + (108916874293919938611655245694071792272261030970690917853640674740329949312124188214815160851734005308520608675899452328817536752794844778067383 : Int) * 1719073398985576822197367564022081013704549089748201079638424519990751683995940354159588215718442167211636703768025346248739736790502332855) * (1258648078407424794283308495413937613699579687465138684329266354582027549771111838828381019057282009021767952105499115872469262889119111058626965673253178137640960 : Int) = (-120848261622360890916383353488558535085809211803428780471172326078896354974617631524754484278181632034375424342035637278175959538047285380396359223416897089347853 : Int) * 1719073398985576822197367564022081013704549089748201079638424519990751683995940354159588215718442167211636703768025346248739736790502332855 * 7628170172166210874444293911599621901209573863425082935328886997466833634976435386838672842771406115283442133972721914378601593267388551870466458625776837197824 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P02LogY) * q11EdgeS000G014082P02LogP6) / ((1 : Rat) - (q11EdgeS000G014082P02LogY ^ 2))))) = N3.frac (-120848261622360890916383353488558535085809211803428780471172326078896354974617631524754484278181632034375424342035637278175959538047285380396359223416897089347853) (1258648078407424794283308495413937613699579687465138684329266354582027549771111838828381019057282009021767952105499115872469262889119111058626965673253178137640960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1258648078407424794283308495413937613699579687465138684329266354582027549771111838828381019057282009021767952105499115872469262889119111058626965673253178137640960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998852427753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1258648078407424794283308495413937613699579687465138684329266354582027549771111838828381019057282009021767952105499115872469262889119111058626965673253178137640960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-120848261622360890916383353488558535085809211803428780471172326078896354974617631524754484278181632034375424342035637278175959538047285380396359223416897089347853 : Int) * 998852427753 + (1 : Int) * 1258648078407424794283308495413937613699579687465138684329266354582027549771111838828381019057282009021767952105499115872469262889119111058626965673253178137640960) * (1258648078407424794283308495413937613699579687465138684329266354582027549771111838828381019057282009021767952105499115872469262889119111058626965673253178137640960 : Int) = (-120848261621100796788926651702611518459502477010771958515435563623535685138956869633730357913529755520013789824319781380009873763943833484804959880820812812427533 : Int) * 1258648078407424794283308495413937613699579687465138684329266354582027549771111838828381019057282009021767952105499115872469262889119111058626965673253178137640960 * 998852427753 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P02LogY) * q11EdgeS000G014082P02LogP6) / ((1 : Rat) - (q11EdgeS000G014082P02LogY ^ 2))))) + ((q11EdgeS000G014082P02LogUp - q11EdgeS000G014082P02LogDown) / q11EdgeS000G014082P02LogDown)) = N3.frac (-120848261621100796788926651702611518459502477010771958515435563623535685138956869633730357913529755520013789824319781380009873763943833484804959880820812812427533) (1258648078407424794283308495413937613699579687465138684329266354582027549771111838828381019057282009021767952105499115872469262889119111058626965673253178137640960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G014082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1258648078407424794283308495413937613699579687465138684329266354582027549771111838828381019057282009021767952105499115872469262889119111058626965673253178137640960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (120034034577124099186259126225847016687353104349626415665556559999659304597006973154867269426086617376496119700002585971114088333999549013006874625516240896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-120848261621100796788926651702611518459502477010771958515435563623535685138956869633730357913529755520013789824319781380009873763943833484804959880820812812427533 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1258648078407424794283308495413937613699579687465138684329266354582027549771111838828381019057282009021767952105499115872469262889119111058626965673253178137640960) * (120034034577124099186259126225847016687353104349626415665556559999659304597006973154867269426086617376496119700002585971114088333999549013006874625516240896000000000000000000000 : Int) = (154877516947698417003118263229072609599942611720870199563644065860877439297875919370656441123763496699179467947372514230461173885886170236231575251606334167113863429150779788931 : Int) * 1258648078407424794283308495413937613699579687465138684329266354582027549771111838828381019057282009021767952105499115872469262889119111058626965673253178137640960 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P02LogY) * q11EdgeS000G014082P02LogP6) / ((1 : Rat) - (q11EdgeS000G014082P02LogY ^ 2))))) + ((q11EdgeS000G014082P02LogUp - q11EdgeS000G014082P02LogDown) / q11EdgeS000G014082P02LogDown)) + ((q11EdgeS000G014082P02LogK : Rat) * L2.hi)) = N3.frac (154877516947698417003118263229072609599942611720870199563644065860877439297875919370656441123763496699179467947372514230461173885886170236231575251606334167113863429150779788931) (120034034577124099186259126225847016687353104349626415665556559999659304597006973154867269426086617376496119700002585971114088333999549013006874625516240896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (120034034577124099186259126225847016687353104349626415665556559999659304597006973154867269426086617376496119700002585971114088333999549013006874625516240896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418677888857 : Int) * 120034034577124099186259126225847016687353104349626415665556559999659304597006973154867269426086617376496119700002585971114088333999549013006874625516240896000000000000000000000 ≤ (154877516947578241634566769113592033269652348466020179438323999203020131968150467051599791489862261969315206546381820973319060703328709581293500539742520837295713487577969963389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74221540682394439208609326035249513461796725643492650754877110660886779744371422471863517007255085989890378648277077355612404358893250706370567632682290722171710163474515492864 rfl
  have hInt115 : (154877516947578241634566769113592033269652348466020179438323999203020131968150467051599791489862261969315206546381820973319060703328709581293500539742520837295713487577969963389 : Int) * 1099511627776 < ((1418677888857 : Int)+1) * 120034034577124099186259126225847016687353104349626415665556559999659304597006973154867269426086617376496119700002585971114088333999549013006874625516240896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45812493894729659977649800190597503225556378706133764910679449338772524852635550683003752418831531386605741051725508615501683975106298306636306992833950173828289836525484507135 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082P02LogY) * q11EdgeS000G014082P02LogP6) / ((1 : Rat) - (q11EdgeS000G014082P02LogY ^ 2))))) + ((q11EdgeS000G014082P02LogK : Rat) * L2.lo))) = N3.frac (1418677888857) 1099511627776 := root129_rdn_cert (1418677888857 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (120034034577124099186259126225847016687353104349626415665556559999659304597006973154867269426086617376496119700002585971114088333999549013006874625516240896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418677888859 : Int)-1) * 120034034577124099186259126225847016687353104349626415665556559999659304597006973154867269426086617376496119700002585971114088333999549013006874625516240896000000000000000000000 < (154877516947698417003118263229072609599942611720870199563644065860877439297875919370656441123763496699179467947372514230461173885886170236231575251606334167113863429150779788931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86321721199904354211284001237466462678149176030892239066832593103955505651215393044657318630486161144637661135306694498679731388931280614247266106126850153731135067245516947455 rfl
  have hInt119 : (154877516947698417003118263229072609599942611720870199563644065860877439297875919370656441123763496699179467947372514230461173885886170236231575251606334167113863429150779788931 : Int) * 1099511627776 ≤ (1418677888859 : Int) * 120034034577124099186259126225847016687353104349626415665556559999659304597006973154867269426086617376496119700002585971114088333999549013006874625516240896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33712313377219744974975124988380554009203928318734176598723966895703798945791580110209950795600456231858458564695891472434356945068268398759608519389390742268864932754483052544 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P02LogY) * q11EdgeS000G014082P02LogP6) / ((1 : Rat) - (q11EdgeS000G014082P02LogY ^ 2))))) + ((q11EdgeS000G014082P02LogUp - q11EdgeS000G014082P02LogDown) / q11EdgeS000G014082P02LogDown)) + ((q11EdgeS000G014082P02LogK : Rat) * L2.hi))) = N3.frac (1418677888859) 1099511627776 := root129_rup_cert (1418677888859 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G014082P02LogPositive.lo = N3.frac (1418677888857) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G014082P02LogPositive.hi = N3.frac (1418677888859) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418677888857 : Int) * 1099511627776 = (1418677888857 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082P02LogY) * q11EdgeS000G014082P02LogP6) / ((1 : Rat) - (q11EdgeS000G014082P02LogY ^ 2))))) + ((q11EdgeS000G014082P02LogK : Rat) * L2.lo))) = q11EdgeS000G014082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418677888859 : Int) * 1099511627776 = (1418677888859 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G014082P02LogY * q11EdgeS000G014082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P02LogY) * q11EdgeS000G014082P02LogP6) / ((1 : Rat) - (q11EdgeS000G014082P02LogY ^ 2))))) + ((q11EdgeS000G014082P02LogUp - q11EdgeS000G014082P02LogDown) / q11EdgeS000G014082P02LogDown)) + ((q11EdgeS000G014082P02LogK : Rat) * L2.hi))) = q11EdgeS000G014082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G014082P02LogValue : QI := ⟨((1418677888857 : Rat) / 1099511627776), ((1418677888859 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G014082P02LogValue_exact : logI q11EdgeS000G014082P02LogArgument = q11EdgeS000G014082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G014082P02LogArgument q11EdgeS000G014082P02LogK q11EdgeS000G014082P02LogPositive q11EdgeS000G014082P02LogValue q11EdgeS000G014082P02LogK_exact q11EdgeS000G014082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P02LogArgument = N3.frac (90867574622691267831197938473989545453524121) (25006185125403884629324626977491878025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25006185125403884629324626977491878025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25006185125403884629324626977491878024999999 rfl
  have hInt7 : (0 : Int) * 25006185125403884629324626977491878025000000 < (90867574622691267831197938473989545453524121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90867574622691267831197938473989545453524120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G014082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082P02LogPositive.lo = N3.frac (1418677888857) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G014082P02LogPositive.hi = N3.frac (1418677888859) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G014082P02LogValue.lo = N3.frac (1418677888857) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G014082P02LogValue.hi = N3.frac (1418677888859) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1418677888857 : Int) * 1099511627776 = (1418677888857 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G014082P02LogPositive.lo = q11EdgeS000G014082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1418677888859 : Int) * 1099511627776 = (1418677888859 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G014082P02LogPositive.hi = q11EdgeS000G014082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G014082P02AtanMagnitude : Rat := ((9531597868017068657989 : Rat) / 127344827550000000000)
def q11EdgeS000G014082P02AtanReduced : Rat := ((127344827550000000000 : Rat) / 9531597868017068657989)
def q11EdgeS000G014082P02AtanRatio : Rat := ((127344827550000000000 : Rat) / 9531597868017068657989)
def q11EdgeS000G014082P02AtanDown : Rat := ((3672446125 : Rat) / 274877906944)
def q11EdgeS000G014082P02AtanUp : Rat := ((14689784501 : Rat) / 1099511627776)
def q11EdgeS000G014082P02AtanIndex : Nat := 0
theorem q11EdgeS000G014082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G014082P02AtanArgument = q11EdgeS000G014082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G014082P02AtanArgument = N3.frac (9531597868017068657989) (127344827550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt5 : (0 : Int) * 127344827550000000000 ≤ (9531597868017068657989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531597868017068657989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G014082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G014082P02AtanMagnitude = N3.frac (9531597868017068657989) (127344827550000000000) := rfl
  have hInt8 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9531597868017068657989 : Int) * 127344827550000000000 = (9531597868017068657989 : Int) * 127344827550000000000 := rfl
  have hBridge11 : q11EdgeS000G014082P02AtanArgument = q11EdgeS000G014082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G014082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G014082P02AtanMagnitude = q11EdgeS000G014082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G014082P02AtanMagnitude = N3.frac (9531597868017068657989) (127344827550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt5 : (1 : Int) * 127344827550000000000 < (9531597868017068657989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9404253040467068657988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G014082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9531597868017068657989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9531597868017068657989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 127344827550000000000 * (9531597868017068657989 : Int) = (127344827550000000000 : Int) * 1 * (9531597868017068657989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G014082P02AtanMagnitude) = N3.frac (127344827550000000000) (9531597868017068657989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G014082P02AtanReduced = N3.frac (127344827550000000000) (9531597868017068657989) := rfl
  have hInt14 : (9531597868017068657989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9531597868017068657989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (127344827550000000000 : Int) * 9531597868017068657989 = (127344827550000000000 : Int) * 9531597868017068657989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G014082P02AtanMagnitude) = q11EdgeS000G014082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G014082P02AtanIndex_exact : atIdx q11EdgeS000G014082P02AtanReduced = q11EdgeS000G014082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G014082P02AtanReduced = N3.frac (127344827550000000000) (9531597868017068657989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9531597868017068657989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9531597868017068657988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (127344827550000000000 : Int) * 8 < (1 : Int) * 9531597868017068657989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8512839247617068657988 rfl
  have hBridge13 : q11EdgeS000G014082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G014082P02AtanIndex]
theorem q11EdgeS000G014082P02AtanRatio_exact : (q11EdgeS000G014082P02AtanReduced - (q11EdgeS000G014082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G014082P02AtanReduced * ((q11EdgeS000G014082P02AtanIndex : Rat) / 4)) = q11EdgeS000G014082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G014082P02AtanReduced = N3.frac (127344827550000000000) (9531597868017068657989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G014082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G014082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G014082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G014082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9531597868017068657989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9531597868017068657989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((127344827550000000000 : Int) * 1 - (0 : Int) * 9531597868017068657989) * (9531597868017068657989 : Int) = (127344827550000000000 : Int) * 9531597868017068657989 * 1 := rfl
  have hBridge16 : (q11EdgeS000G014082P02AtanReduced - ((q11EdgeS000G014082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (127344827550000000000) (9531597868017068657989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9531597868017068657989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127344827550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9531597868017068657989 * 1 := rfl
  have hBridge22 : (q11EdgeS000G014082P02AtanReduced * ((q11EdgeS000G014082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G014082P02AtanReduced * ((q11EdgeS000G014082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9531597868017068657989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9531597868017068657989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (127344827550000000000 : Int) * 1 * (9531597868017068657989 : Int) = (127344827550000000000 : Int) * 9531597868017068657989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082P02AtanReduced - ((q11EdgeS000G014082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082P02AtanReduced * ((q11EdgeS000G014082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (127344827550000000000) (9531597868017068657989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G014082P02AtanRatio = N3.frac (127344827550000000000) (9531597868017068657989) := rfl
  have hInt35 : (9531597868017068657989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9531597868017068657989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (127344827550000000000 : Int) * 9531597868017068657989 = (127344827550000000000 : Int) * 9531597868017068657989 := rfl
  have hBridge38 : ((q11EdgeS000G014082P02AtanReduced - ((q11EdgeS000G014082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082P02AtanReduced * ((q11EdgeS000G014082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G014082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G014082P02AtanDown_exact : rdn q11EdgeS000G014082P02AtanRatio = q11EdgeS000G014082P02AtanDown := by
  have hBridge1 : q11EdgeS000G014082P02AtanRatio = N3.frac (127344827550000000000) (9531597868017068657989) := rfl
  have hInt2 : 0 < (9531597868017068657989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (14689784500 : Int) * 9531597868017068657989 ≤ (127344827550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6524329121237386629500 rfl
  have hInt4 : (127344827550000000000 : Int) * 1099511627776 < ((14689784500 : Int)+1) * 9531597868017068657989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3007268746779682028488 rfl
  have hBridge5 : (rdn q11EdgeS000G014082P02AtanRatio) = N3.frac (14689784500) 1099511627776 := root129_rdn_cert (14689784500 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082P02AtanDown = N3.frac (3672446125) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14689784500 : Int) * 274877906944 = (3672446125 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G014082P02AtanRatio) = q11EdgeS000G014082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G014082P02AtanUp_exact : rup q11EdgeS000G014082P02AtanRatio = q11EdgeS000G014082P02AtanUp := by
  have hBridge1 : q11EdgeS000G014082P02AtanRatio = N3.frac (127344827550000000000) (9531597868017068657989) := rfl
  have hInt2 : 0 < (9531597868017068657989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((14689784501 : Int)-1) * 9531597868017068657989 < (127344827550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6524329121237386629499 rfl
  have hInt4 : (127344827550000000000 : Int) * 1099511627776 ≤ (14689784501 : Int) * 9531597868017068657989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007268746779682028489 rfl
  have hBridge5 : (rup q11EdgeS000G014082P02AtanRatio) = N3.frac (14689784501) 1099511627776 := root129_rup_cert (14689784501 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082P02AtanUp = N3.frac (14689784501) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14689784501 : Int) * 1099511627776 = (14689784501 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G014082P02AtanRatio) = q11EdgeS000G014082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G014082P02AtanH0 : Rat := ((1706497863233217042447291868489353115817616338550131884804126361981842819071496852285237662028866361047481704517179593 : Rat) / (693 * 2 ^ 380))
def q11EdgeS000G014082P02AtanH1 : Rat := ((7528078740784785783190811874640374485717050045425055839831119430265954533273683235866457911071 : Rat) / (693 * 2 ^ 304))
def q11EdgeS000G014082P02AtanH2 : Rat := ((298893780736524191633321804063249787378427965594834428212505113137135133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G014082P02AtanH3 : Rat := ((565111631816415368498444516588233486927445522479 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G014082P02AtanH4 : Rat := ((831015119240188309969871 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G014082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082P02AtanP1 : Rat := ((13486860541027515625 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G014082P02AtanP2 : Rat := ((181895407253125011475147663359619140625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G014082P02AtanP3 : Rat := ((2453197990676301882019540491007069740408272098541259765625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G014082P02AtanP4 : Rat := ((33085939179780203032375580658087458152770304599133301355400145053863525390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G014082P02AtanP5 : Rat := ((446225447586613905625558403918585261224131758650336565261693560837735482306219637393951416015625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G014082P02AtanP6 : Rat := ((6018180381458244935664491982147485591605742295304529888819019391549766366996283121828143499442376196384429931640625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G014082P02AtanH6_exact : hsum (-q11EdgeS000G014082P02AtanDown ^ 2) 6 0 = q11EdgeS000G014082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G014082P02AtanDown = N3.frac (3672446125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3672446125 : Int) * (3672446125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13486860541027515625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanDown) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P02AtanDown ^ 2) = (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanDown) := pow_two q11EdgeS000G014082P02AtanDown
  have hBridge8 : (q11EdgeS000G014082P02AtanDown ^ 2) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P02AtanDown ^ 2)) = N3.frac (-13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G014082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G014082P02AtanH5_exact : hsum (-q11EdgeS000G014082P02AtanDown ^ 2) 5 1 = q11EdgeS000G014082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G014082P02AtanDown = N3.frac (3672446125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3672446125 : Int) * (3672446125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13486860541027515625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanDown) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P02AtanDown ^ 2) = (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanDown) := pow_two q11EdgeS000G014082P02AtanDown
  have hBridge8 : (q11EdgeS000G014082P02AtanDown ^ 2) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P02AtanDown ^ 2)) = N3.frac (-13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13486860541027515625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P02AtanDown ^ 2)) * q11EdgeS000G014082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082P02AtanDown ^ 2)) * q11EdgeS000G014082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082P02AtanDown ^ 2)) * q11EdgeS000G014082P02AtanH6)) = q11EdgeS000G014082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P02AtanDown ^ 2) 5 0 q11EdgeS000G014082P02AtanH6 q11EdgeS000G014082P02AtanH5 q11EdgeS000G014082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_315cd7447f5af70e : q11EdgeS000G014082P02AtanH4 = N3.frac (831015119240188309969871) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G014082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P02AtanH4_exact : hsum (-q11EdgeS000G014082P02AtanDown ^ 2) 4 2 = q11EdgeS000G014082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G014082P02AtanDown = N3.frac (3672446125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3672446125 : Int) * (3672446125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13486860541027515625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanDown) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P02AtanDown ^ 2) = (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanDown) := pow_two q11EdgeS000G014082P02AtanDown
  have hBridge8 : (q11EdgeS000G014082P02AtanDown ^ 2) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P02AtanDown ^ 2)) = N3.frac (-13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P02AtanH4 = N3.frac (831015119240188309969871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_315cd7447f5af70e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13486860541027515625 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-13486860541027515625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P02AtanDown ^ 2)) * q11EdgeS000G014082P02AtanH5) = N3.frac (-13486860541027515625) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-13486860541027515625 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831015119240188309969871 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082P02AtanDown ^ 2)) * q11EdgeS000G014082P02AtanH5)) = N3.frac (831015119240188309969871) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831015119240188309969871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831015119240188309969871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082P02AtanDown ^ 2)) * q11EdgeS000G014082P02AtanH5)) = q11EdgeS000G014082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P02AtanDown ^ 2) 4 1 q11EdgeS000G014082P02AtanH5 q11EdgeS000G014082P02AtanH4 q11EdgeS000G014082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f9ea36416d45b8aa : q11EdgeS000G014082P02AtanH3 = N3.frac (565111631816415368498444516588233486927445522479) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G014082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P02AtanH3_exact : hsum (-q11EdgeS000G014082P02AtanDown ^ 2) 3 3 = q11EdgeS000G014082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G014082P02AtanDown = N3.frac (3672446125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3672446125 : Int) * (3672446125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13486860541027515625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanDown) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P02AtanDown ^ 2) = (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanDown) := pow_two q11EdgeS000G014082P02AtanDown
  have hBridge8 : (q11EdgeS000G014082P02AtanDown ^ 2) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P02AtanDown ^ 2)) = N3.frac (-13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P02AtanH3 = N3.frac (565111631816415368498444516588233486927445522479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f9ea36416d45b8aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P02AtanH4 = N3.frac (831015119240188309969871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_315cd7447f5af70e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13486860541027515625 : Int) * (831015119240188309969871 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-11207785020677771519532473395226725731734375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P02AtanDown ^ 2)) * q11EdgeS000G014082P02AtanH4) = N3.frac (-11207785020677771519532473395226725731734375) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-11207785020677771519532473395226725731734375 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565111631816415368498444516588233486927445522479 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082P02AtanDown ^ 2)) * q11EdgeS000G014082P02AtanH4)) = N3.frac (565111631816415368498444516588233486927445522479) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565111631816415368498444516588233486927445522479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565111631816415368498444516588233486927445522479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082P02AtanDown ^ 2)) * q11EdgeS000G014082P02AtanH4)) = q11EdgeS000G014082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P02AtanDown ^ 2) 3 2 q11EdgeS000G014082P02AtanH4 q11EdgeS000G014082P02AtanH3 q11EdgeS000G014082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_33044284ec746101 : q11EdgeS000G014082P02AtanH2 = N3.frac (298893780736524191633321804063249787378427965594834428212505113137135133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G014082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P02AtanH2_exact : hsum (-q11EdgeS000G014082P02AtanDown ^ 2) 2 4 = q11EdgeS000G014082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G014082P02AtanDown = N3.frac (3672446125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3672446125 : Int) * (3672446125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13486860541027515625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanDown) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P02AtanDown ^ 2) = (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanDown) := pow_two q11EdgeS000G014082P02AtanDown
  have hBridge8 : (q11EdgeS000G014082P02AtanDown ^ 2) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P02AtanDown ^ 2)) = N3.frac (-13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P02AtanH2 = N3.frac (298893780736524191633321804063249787378427965594834428212505113137135133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_33044284ec746101
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P02AtanH3 = N3.frac (565111631816415368498444516588233486927445522479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f9ea36416d45b8aa
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13486860541027515625 : Int) * (565111631816415368498444516588233486927445522479 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-7621581768420481989211844324775506172138352459087891594343461234375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P02AtanDown ^ 2)) * q11EdgeS000G014082P02AtanH3) = N3.frac (-7621581768420481989211844324775506172138352459087891594343461234375) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-7621581768420481989211844324775506172138352459087891594343461234375 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298893780736524191633321804063249787378427965594834428212505113137135133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082P02AtanDown ^ 2)) * q11EdgeS000G014082P02AtanH3)) = N3.frac (298893780736524191633321804063249787378427965594834428212505113137135133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298893780736524191633321804063249787378427965594834428212505113137135133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298893780736524191633321804063249787378427965594834428212505113137135133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082P02AtanDown ^ 2)) * q11EdgeS000G014082P02AtanH3)) = q11EdgeS000G014082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P02AtanDown ^ 2) 2 3 q11EdgeS000G014082P02AtanH3 q11EdgeS000G014082P02AtanH2 q11EdgeS000G014082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_864e81c00f23bd96 : q11EdgeS000G014082P02AtanH1 = N3.frac (7528078740784785783190811874640374485717050045425055839831119430265954533273683235866457911071) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G014082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P02AtanH1_exact : hsum (-q11EdgeS000G014082P02AtanDown ^ 2) 1 5 = q11EdgeS000G014082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G014082P02AtanDown = N3.frac (3672446125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3672446125 : Int) * (3672446125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13486860541027515625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanDown) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P02AtanDown ^ 2) = (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanDown) := pow_two q11EdgeS000G014082P02AtanDown
  have hBridge8 : (q11EdgeS000G014082P02AtanDown ^ 2) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P02AtanDown ^ 2)) = N3.frac (-13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P02AtanH1 = N3.frac (7528078740784785783190811874640374485717050045425055839831119430265954533273683235866457911071) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_864e81c00f23bd96
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P02AtanH2 = N3.frac (298893780736524191633321804063249787378427965594834428212505113137135133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_33044284ec746101
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13486860541027515625 : Int) * (298893780736524191633321804063249787378427965594834428212505113137135133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-806227747474791657363389720687197529177137564244542520055670547838750651609230187378790625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P02AtanDown ^ 2)) * q11EdgeS000G014082P02AtanH2) = N3.frac (-806227747474791657363389720687197529177137564244542520055670547838750651609230187378790625) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-806227747474791657363389720687197529177137564244542520055670547838750651609230187378790625 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7528078740784785783190811874640374485717050045425055839831119430265954533273683235866457911071 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082P02AtanDown ^ 2)) * q11EdgeS000G014082P02AtanH2)) = N3.frac (7528078740784785783190811874640374485717050045425055839831119430265954533273683235866457911071) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7528078740784785783190811874640374485717050045425055839831119430265954533273683235866457911071 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7528078740784785783190811874640374485717050045425055839831119430265954533273683235866457911071 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082P02AtanDown ^ 2)) * q11EdgeS000G014082P02AtanH2)) = q11EdgeS000G014082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P02AtanDown ^ 2) 1 4 q11EdgeS000G014082P02AtanH2 q11EdgeS000G014082P02AtanH1 q11EdgeS000G014082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f4e0af2a355c362f : q11EdgeS000G014082P02AtanH0 = N3.frac (1706497863233217042447291868489353115817616338550131884804126361981842819071496852285237662028866361047481704517179593) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G014082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P02AtanH0_exact : hsum (-q11EdgeS000G014082P02AtanDown ^ 2) 0 6 = q11EdgeS000G014082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G014082P02AtanDown = N3.frac (3672446125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3672446125 : Int) * (3672446125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13486860541027515625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanDown) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P02AtanDown ^ 2) = (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanDown) := pow_two q11EdgeS000G014082P02AtanDown
  have hBridge8 : (q11EdgeS000G014082P02AtanDown ^ 2) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P02AtanDown ^ 2)) = N3.frac (-13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P02AtanH0 = N3.frac (1706497863233217042447291868489353115817616338550131884804126361981842819071496852285237662028866361047481704517179593) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f4e0af2a355c362f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P02AtanH1 = N3.frac (7528078740784785783190811874640374485717050045425055839831119430265954533273683235866457911071) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_864e81c00f23bd96
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13486860541027515625 : Int) * (7528078740784785783190811874640374485717050045425055839831119430265954533273683235866457911071 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-101530148118838434544055848117157114899868601902774001384096089550005156476082321642745135836547644955370312984375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P02AtanDown ^ 2)) * q11EdgeS000G014082P02AtanH1) = N3.frac (-101530148118838434544055848117157114899868601902774001384096089550005156476082321642745135836547644955370312984375) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-101530148118838434544055848117157114899868601902774001384096089550005156476082321642745135836547644955370312984375 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1706497863233217042447291868489353115817616338550131884804126361981842819071496852285237662028866361047481704517179593 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082P02AtanDown ^ 2)) * q11EdgeS000G014082P02AtanH1)) = N3.frac (1706497863233217042447291868489353115817616338550131884804126361981842819071496852285237662028866361047481704517179593) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1706497863233217042447291868489353115817616338550131884804126361981842819071496852285237662028866361047481704517179593 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1706497863233217042447291868489353115817616338550131884804126361981842819071496852285237662028866361047481704517179593 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082P02AtanDown ^ 2)) * q11EdgeS000G014082P02AtanH1)) = q11EdgeS000G014082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P02AtanDown ^ 2) 0 5 q11EdgeS000G014082P02AtanH1 q11EdgeS000G014082P02AtanH0 q11EdgeS000G014082P02AtanH1_exact hBridge33
theorem q11EdgeS000G014082P02AtanP0_exact : (q11EdgeS000G014082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G014082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G014082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_38e9981e21f1de67 : q11EdgeS000G014082P02AtanP1 = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G014082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P02AtanP1_exact : (q11EdgeS000G014082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G014082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G014082P02AtanP1 = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_38e9981e21f1de67
  have hBridge2 : q11EdgeS000G014082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082P02AtanDown = N3.frac (3672446125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3672446125 : Int) * (3672446125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13486860541027515625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanDown) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P02AtanDown ^ 2) = (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanDown) := pow_two q11EdgeS000G014082P02AtanDown
  have hBridge10 : (q11EdgeS000G014082P02AtanDown ^ 2) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13486860541027515625 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13486860541027515625 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P02AtanP0 * (q11EdgeS000G014082P02AtanDown ^ 2)) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13486860541027515625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (13486860541027515625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P02AtanP0 * (q11EdgeS000G014082P02AtanDown ^ 2)) = q11EdgeS000G014082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P02AtanDown ^ 2) 0 q11EdgeS000G014082P02AtanP0 q11EdgeS000G014082P02AtanP1 q11EdgeS000G014082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_42c0659646559c48 : q11EdgeS000G014082P02AtanP2 = N3.frac (181895407253125011475147663359619140625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G014082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P02AtanP2_exact : (q11EdgeS000G014082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G014082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G014082P02AtanP2 = N3.frac (181895407253125011475147663359619140625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_42c0659646559c48
  have hBridge2 : q11EdgeS000G014082P02AtanP1 = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_38e9981e21f1de67
  have hBridge3 : q11EdgeS000G014082P02AtanDown = N3.frac (3672446125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3672446125 : Int) * (3672446125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13486860541027515625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanDown) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P02AtanDown ^ 2) = (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanDown) := pow_two q11EdgeS000G014082P02AtanDown
  have hBridge10 : (q11EdgeS000G014082P02AtanDown ^ 2) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13486860541027515625 : Int) * (13486860541027515625 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (181895407253125011475147663359619140625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P02AtanP1 * (q11EdgeS000G014082P02AtanDown ^ 2)) = N3.frac (181895407253125011475147663359619140625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (181895407253125011475147663359619140625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (181895407253125011475147663359619140625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P02AtanP1 * (q11EdgeS000G014082P02AtanDown ^ 2)) = q11EdgeS000G014082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P02AtanDown ^ 2) 1 q11EdgeS000G014082P02AtanP1 q11EdgeS000G014082P02AtanP2 q11EdgeS000G014082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5bd484df0400b6c9 : q11EdgeS000G014082P02AtanP3 = N3.frac (2453197990676301882019540491007069740408272098541259765625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G014082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P02AtanP3_exact : (q11EdgeS000G014082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G014082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G014082P02AtanP3 = N3.frac (2453197990676301882019540491007069740408272098541259765625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5bd484df0400b6c9
  have hBridge2 : q11EdgeS000G014082P02AtanP2 = N3.frac (181895407253125011475147663359619140625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_42c0659646559c48
  have hBridge3 : q11EdgeS000G014082P02AtanDown = N3.frac (3672446125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3672446125 : Int) * (3672446125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13486860541027515625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanDown) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P02AtanDown ^ 2) = (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanDown) := pow_two q11EdgeS000G014082P02AtanDown
  have hBridge10 : (q11EdgeS000G014082P02AtanDown ^ 2) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (181895407253125011475147663359619140625 : Int) * (13486860541027515625 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2453197990676301882019540491007069740408272098541259765625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P02AtanP2 * (q11EdgeS000G014082P02AtanDown ^ 2)) = N3.frac (2453197990676301882019540491007069740408272098541259765625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2453197990676301882019540491007069740408272098541259765625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2453197990676301882019540491007069740408272098541259765625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P02AtanP2 * (q11EdgeS000G014082P02AtanDown ^ 2)) = q11EdgeS000G014082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P02AtanDown ^ 2) 2 q11EdgeS000G014082P02AtanP2 q11EdgeS000G014082P02AtanP3 q11EdgeS000G014082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_07c3c510a93b1828 : q11EdgeS000G014082P02AtanP4 = N3.frac (33085939179780203032375580658087458152770304599133301355400145053863525390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G014082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P02AtanP4_exact : (q11EdgeS000G014082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G014082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G014082P02AtanP4 = N3.frac (33085939179780203032375580658087458152770304599133301355400145053863525390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_07c3c510a93b1828
  have hBridge2 : q11EdgeS000G014082P02AtanP3 = N3.frac (2453197990676301882019540491007069740408272098541259765625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5bd484df0400b6c9
  have hBridge3 : q11EdgeS000G014082P02AtanDown = N3.frac (3672446125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3672446125 : Int) * (3672446125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13486860541027515625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanDown) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P02AtanDown ^ 2) = (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanDown) := pow_two q11EdgeS000G014082P02AtanDown
  have hBridge10 : (q11EdgeS000G014082P02AtanDown ^ 2) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2453197990676301882019540491007069740408272098541259765625 : Int) * (13486860541027515625 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (33085939179780203032375580658087458152770304599133301355400145053863525390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P02AtanP3 * (q11EdgeS000G014082P02AtanDown ^ 2)) = N3.frac (33085939179780203032375580658087458152770304599133301355400145053863525390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33085939179780203032375580658087458152770304599133301355400145053863525390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (33085939179780203032375580658087458152770304599133301355400145053863525390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P02AtanP3 * (q11EdgeS000G014082P02AtanDown ^ 2)) = q11EdgeS000G014082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P02AtanDown ^ 2) 3 q11EdgeS000G014082P02AtanP3 q11EdgeS000G014082P02AtanP4 q11EdgeS000G014082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_815ebfd835596a6d : q11EdgeS000G014082P02AtanP5 = N3.frac (446225447586613905625558403918585261224131758650336565261693560837735482306219637393951416015625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G014082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P02AtanP5_exact : (q11EdgeS000G014082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G014082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G014082P02AtanP5 = N3.frac (446225447586613905625558403918585261224131758650336565261693560837735482306219637393951416015625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_815ebfd835596a6d
  have hBridge2 : q11EdgeS000G014082P02AtanP4 = N3.frac (33085939179780203032375580658087458152770304599133301355400145053863525390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_07c3c510a93b1828
  have hBridge3 : q11EdgeS000G014082P02AtanDown = N3.frac (3672446125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3672446125 : Int) * (3672446125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13486860541027515625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanDown) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P02AtanDown ^ 2) = (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanDown) := pow_two q11EdgeS000G014082P02AtanDown
  have hBridge10 : (q11EdgeS000G014082P02AtanDown ^ 2) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33085939179780203032375580658087458152770304599133301355400145053863525390625 : Int) * (13486860541027515625 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (446225447586613905625558403918585261224131758650336565261693560837735482306219637393951416015625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P02AtanP4 * (q11EdgeS000G014082P02AtanDown ^ 2)) = N3.frac (446225447586613905625558403918585261224131758650336565261693560837735482306219637393951416015625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (446225447586613905625558403918585261224131758650336565261693560837735482306219637393951416015625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (446225447586613905625558403918585261224131758650336565261693560837735482306219637393951416015625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P02AtanP4 * (q11EdgeS000G014082P02AtanDown ^ 2)) = q11EdgeS000G014082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P02AtanDown ^ 2) 4 q11EdgeS000G014082P02AtanP4 q11EdgeS000G014082P02AtanP5 q11EdgeS000G014082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_53a23aa139255478 : q11EdgeS000G014082P02AtanP6 = N3.frac (6018180381458244935664491982147485591605742295304529888819019391549766366996283121828143499442376196384429931640625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G014082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P02AtanP6_exact : (q11EdgeS000G014082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G014082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G014082P02AtanP6 = N3.frac (6018180381458244935664491982147485591605742295304529888819019391549766366996283121828143499442376196384429931640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_53a23aa139255478
  have hBridge2 : q11EdgeS000G014082P02AtanP5 = N3.frac (446225447586613905625558403918585261224131758650336565261693560837735482306219637393951416015625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_815ebfd835596a6d
  have hBridge3 : q11EdgeS000G014082P02AtanDown = N3.frac (3672446125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3672446125 : Int) * (3672446125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (13486860541027515625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanDown) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P02AtanDown ^ 2) = (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanDown) := pow_two q11EdgeS000G014082P02AtanDown
  have hBridge10 : (q11EdgeS000G014082P02AtanDown ^ 2) = N3.frac (13486860541027515625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (446225447586613905625558403918585261224131758650336565261693560837735482306219637393951416015625 : Int) * (13486860541027515625 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (6018180381458244935664491982147485591605742295304529888819019391549766366996283121828143499442376196384429931640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P02AtanP5 * (q11EdgeS000G014082P02AtanDown ^ 2)) = N3.frac (6018180381458244935664491982147485591605742295304529888819019391549766366996283121828143499442376196384429931640625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6018180381458244935664491982147485591605742295304529888819019391549766366996283121828143499442376196384429931640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (6018180381458244935664491982147485591605742295304529888819019391549766366996283121828143499442376196384429931640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P02AtanP5 * (q11EdgeS000G014082P02AtanDown ^ 2)) = q11EdgeS000G014082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P02AtanDown ^ 2) 5 q11EdgeS000G014082P02AtanP5 q11EdgeS000G014082P02AtanP6 q11EdgeS000G014082P02AtanP5_exact hBridge19
def q11EdgeS000G014082P02AtanSeries : QI := ⟨((6155795799806966437506897304727086371630259395921315242211470192333505866697701334940035475051003353142042547399854316512177280580504952179584189141375 : Rat) / (9009 * 2 ^ 494)), ((6155795800226044201806391775852758207658993607086701947899379479033743073441386017286092840451698719725767951663172041106286569463566522300853238820481 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS000G014082P02AtanShifted : QI := ⟨((6155795799806966437506897304727086371630259395921315242211470192333505866697701334940035475051003353142042547399854316512177280580504952179584189141375 : Rat) / (9009 * 2 ^ 494)), ((6155795800226044201806391775852758207658993607086701947899379479033743073441386017286092840451698719725767951663172041106286569463566522300853238820481 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS000G014082P02AtanPositive : QI := ⟨((68439208009401749120697868141645521504534319098309135721787816832493356990321210920975956251637437917159355436398481098100030557027155061642755473662494278381719946063 : Rat) / (859165191650390625 * 2 ^ 494)), ((68439208009441715490956523579598881448223103815940749859937472942471354881440140723372906404518424054528742775724732675138921701384839143266267101724879884447242353841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G014082P02AtanValue : QI := ⟨((428104978903 : Rat) / 274877906944), ((856209957807 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2984ae6f499a28d1 : q11EdgeS000G014082P02AtanSeries.lo = N3.frac (6155795799806966437506897304727086371630259395921315242211470192333505866697701334940035475051003353142042547399854316512177280580504952179584189141375) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_692ad45753a0d6d7 : q11EdgeS000G014082P02AtanSeries.hi = N3.frac (6155795800226044201806391775852758207658993607086701947899379479033743073441386017286092840451698719725767951663172041106286569463566522300853238820481) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P02AtanSeries_exact : atser q11EdgeS000G014082P02AtanRatio = q11EdgeS000G014082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G014082P02AtanRatio q11EdgeS000G014082P02AtanDown q11EdgeS000G014082P02AtanUp q11EdgeS000G014082P02AtanH0 q11EdgeS000G014082P02AtanP6 q11EdgeS000G014082P02AtanSeries
    q11EdgeS000G014082P02AtanDown_exact q11EdgeS000G014082P02AtanUp_exact q11EdgeS000G014082P02AtanH0_exact q11EdgeS000G014082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P02AtanDown = N3.frac (3672446125) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G014082P02AtanUp = N3.frac (14689784501) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G014082P02AtanH0 = N3.frac (1706497863233217042447291868489353115817616338550131884804126361981842819071496852285237662028866361047481704517179593) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f4e0af2a355c362f
  have hBridge7 : q11EdgeS000G014082P02AtanP6 = N3.frac (6018180381458244935664491982147485591605742295304529888819019391549766366996283121828143499442376196384429931640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_53a23aa139255478
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (3672446125 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3672446125 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G014082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (3672446125 : Int) * (1706497863233217042447291868489353115817616338550131884804126361981842819071496852285237662028866361047481704517179593 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (6267021465151607898819517539177734453941081329245119958587860242070565981258194713124618446621969905771675126762511192241927125 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanH0) = N3.frac (6267021465151607898819517539177734453941081329245119958587860242070565981258194713124618446621969905771675126762511192241927125) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3672446125 : Int) * (6018180381458244935664491982147485591605742295304529888819019391549766366996283121828143499442376196384429931640625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (22101443221437353463281937879931102639385840820139726485140088590796797239130827840160668510471094123204238712787628173828125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanP6) = N3.frac (22101443221437353463281937879931102639385840820139726485140088590796797239130827840160668510471094123204238712787628173828125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (22101443221437353463281937879931102639385840820139726485140088590796797239130827840160668510471094123204238712787628173828125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (22101443221437353463281937879931102639385840820139726485140088590796797239130827840160668510471094123204238712787628173828125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanP6) / (13 : Rat)) = N3.frac (22101443221437353463281937879931102639385840820139726485140088590796797239130827840160668510471094123204238712787628173828125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((6267021465151607898819517539177734453941081329245119958587860242070565981258194713124618446621969905771675126762511192241927125 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (22101443221437353463281937879931102639385840820139726485140088590796797239130827840160668510471094123204238712787628173828125 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (6155795799806966437506897304727086371630259395921315242211470192333505866697701334940035475051003353142042547399854316512177280580504952179584189141375 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanH0) - ((q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanP6) / (13 : Rat))) = N3.frac (6155795799806966437506897304727086371630259395921315242211470192333505866697701334940035475051003353142042547399854316512177280580504952179584189141375) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((6267021465151607898819517539177734453941081329245119958587860242070565981258194713124618446621969905771675126762511192241927125 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (22101443221437353463281937879931102639385840820139726485140088590796797239130827840160668510471094123204238712787628173828125 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (6155795799806966437506927937327391283802159504687216826719728381108882580358609739102822319411976788469429010086409829448632041655360875832233114922625 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanH0) + ((q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanP6) / (13 : Rat))) = N3.frac (6155795799806966437506927937327391283802159504687216826719728381108882580358609739102822319411976788469429010086409829448632041655360875832233114922625) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14689784501 : Int) * 274877906944 - (3672446125 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G014082P02AtanUp - q11EdgeS000G014082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((6155795799806966437506927937327391283802159504687216826719728381108882580358609739102822319411976788469429010086409829448632041655360875832233114922625 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (6155795800226044201806391775852758207658993607086701947899379479033743073441386017286092840451698719725767951663172041106286569463566522300853238820481 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanH0) + ((q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G014082P02AtanUp - q11EdgeS000G014082P02AtanDown)) = N3.frac (6155795800226044201806391775852758207658993607086701947899379479033743073441386017286092840451698719725767951663172041106286569463566522300853238820481) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G014082P02AtanSeries.lo = N3.frac (6155795799806966437506897304727086371630259395921315242211470192333505866697701334940035475051003353142042547399854316512177280580504952179584189141375) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2984ae6f499a28d1
  have hBridge52 : q11EdgeS000G014082P02AtanSeries.hi = N3.frac (6155795800226044201806391775852758207658993607086701947899379479033743073441386017286092840451698719725767951663172041106286569463566522300853238820481) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_692ad45753a0d6d7
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (6155795799806966437506897304727086371630259395921315242211470192333505866697701334940035475051003353142042547399854316512177280580504952179584189141375 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (6155795799806966437506897304727086371630259395921315242211470192333505866697701334940035475051003353142042547399854316512177280580504952179584189141375 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanH0) - ((q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanP6) / (13 : Rat))) = q11EdgeS000G014082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (6155795800226044201806391775852758207658993607086701947899379479033743073441386017286092840451698719725767951663172041106286569463566522300853238820481 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (6155795800226044201806391775852758207658993607086701947899379479033743073441386017286092840451698719725767951663172041106286569463566522300853238820481 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanH0) + ((q11EdgeS000G014082P02AtanDown * q11EdgeS000G014082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G014082P02AtanUp - q11EdgeS000G014082P02AtanDown)) = q11EdgeS000G014082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0ff3b7b539e3ecb5 : q11EdgeS000G014082P02AtanShifted.lo = N3.frac (6155795799806966437506897304727086371630259395921315242211470192333505866697701334940035475051003353142042547399854316512177280580504952179584189141375) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5279a1e389cfe168 : q11EdgeS000G014082P02AtanShifted.hi = N3.frac (6155795800226044201806391775852758207658993607086701947899379479033743073441386017286092840451698719725767951663172041106286569463566522300853238820481) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P02AtanShifted_exact : atanS q11EdgeS000G014082P02AtanReduced = q11EdgeS000G014082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G014082P02AtanReduced q11EdgeS000G014082P02AtanRatio q11EdgeS000G014082P02AtanIndex q11EdgeS000G014082P02AtanSeries q11EdgeS000G014082P02AtanShifted
    q11EdgeS000G014082P02AtanIndex_exact q11EdgeS000G014082P02AtanRatio_exact q11EdgeS000G014082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P02AtanSeries.lo = N3.frac (6155795799806966437506897304727086371630259395921315242211470192333505866697701334940035475051003353142042547399854316512177280580504952179584189141375) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2984ae6f499a28d1
  have hBridge5 : q11EdgeS000G014082P02AtanSeries.hi = N3.frac (6155795800226044201806391775852758207658993607086701947899379479033743073441386017286092840451698719725767951663172041106286569463566522300853238820481) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_692ad45753a0d6d7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (6155795799806966437506897304727086371630259395921315242211470192333505866697701334940035475051003353142042547399854316512177280580504952179584189141375 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (6155795799806966437506897304727086371630259395921315242211470192333505866697701334940035475051003353142042547399854316512177280580504952179584189141375 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G014082P02AtanSeries.lo) = N3.frac (6155795799806966437506897304727086371630259395921315242211470192333505866697701334940035475051003353142042547399854316512177280580504952179584189141375) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (6155795800226044201806391775852758207658993607086701947899379479033743073441386017286092840451698719725767951663172041106286569463566522300853238820481 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (6155795800226044201806391775852758207658993607086701947899379479033743073441386017286092840451698719725767951663172041106286569463566522300853238820481 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G014082P02AtanSeries.hi) = N3.frac (6155795800226044201806391775852758207658993607086701947899379479033743073441386017286092840451698719725767951663172041106286569463566522300853238820481) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G014082P02AtanShifted.lo = N3.frac (6155795799806966437506897304727086371630259395921315242211470192333505866697701334940035475051003353142042547399854316512177280580504952179584189141375) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0ff3b7b539e3ecb5
  have hBridge17 : q11EdgeS000G014082P02AtanShifted.hi = N3.frac (6155795800226044201806391775852758207658993607086701947899379479033743073441386017286092840451698719725767951663172041106286569463566522300853238820481) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5279a1e389cfe168
  have hInt18 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (6155795799806966437506897304727086371630259395921315242211470192333505866697701334940035475051003353142042547399854316512177280580504952179584189141375 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (6155795799806966437506897304727086371630259395921315242211470192333505866697701334940035475051003353142042547399854316512177280580504952179584189141375 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G014082P02AtanSeries.lo) = q11EdgeS000G014082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (6155795800226044201806391775852758207658993607086701947899379479033743073441386017286092840451698719725767951663172041106286569463566522300853238820481 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (6155795800226044201806391775852758207658993607086701947899379479033743073441386017286092840451698719725767951663172041106286569463566522300853238820481 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G014082P02AtanSeries.hi) = q11EdgeS000G014082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G014082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_04b49b8304759611 : q11EdgeS000G014082P02AtanPositive.lo = N3.frac (68439208009401749120697868141645521504534319098309135721787816832493356990321210920975956251637437917159355436398481098100030557027155061642755473662494278381719946063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_98623b07a21f7a8d : q11EdgeS000G014082P02AtanPositive.hi = N3.frac (68439208009441715490956523579598881448223103815940749859937472942471354881440140723372906404518424054528742775724732675138921701384839143266267101724879884447242353841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P02AtanPositive_exact : atanP q11EdgeS000G014082P02AtanMagnitude = q11EdgeS000G014082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G014082P02AtanMagnitude q11EdgeS000G014082P02AtanReduced q11EdgeS000G014082P02AtanShifted q11EdgeS000G014082P02AtanPositive
    q11EdgeS000G014082P02AtanReduced_exact q11EdgeS000G014082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P02AtanMagnitude = N3.frac (9531597868017068657989) (127344827550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt7 : (1 : Int) * 127344827550000000000 < (9531597868017068657989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9404253040467068657988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G014082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G014082P02AtanShifted.lo = N3.frac (6155795799806966437506897304727086371630259395921315242211470192333505866697701334940035475051003353142042547399854316512177280580504952179584189141375) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0ff3b7b539e3ecb5
  have hBridge24 : q11EdgeS000G014082P02AtanShifted.hi = N3.frac (6155795800226044201806391775852758207658993607086701947899379479033743073441386017286092840451698719725767951663172041106286569463566522300853238820481) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5279a1e389cfe168
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (6155795800226044201806391775852758207658993607086701947899379479033743073441386017286092840451698719725767951663172041106286569463566522300853238820481 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68439208009401749120697868141645521504534319098309135721787816832493356990321210920975956251637437917159355436398481098100030557027155061642755473662494278381719946063 : Int) * 100000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082P02AtanShifted.hi) = N3.frac (68439208009401749120697868141645521504534319098309135721787816832493356990321210920975956251637437917159355436398481098100030557027155061642755473662494278381719946063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (6155795799806966437506897304727086371630259395921315242211470192333505866697701334940035475051003353142042547399854316512177280580504952179584189141375 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68439208009441715490956523579598881448223103815940749859937472942471354881440140723372906404518424054528742775724732675138921701384839143266267101724879884447242353841 : Int) * 200000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082P02AtanShifted.lo) = N3.frac (68439208009441715490956523579598881448223103815940749859937472942471354881440140723372906404518424054528742775724732675138921701384839143266267101724879884447242353841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G014082P02AtanPositive.lo = N3.frac (68439208009401749120697868141645521504534319098309135721787816832493356990321210920975956251637437917159355436398481098100030557027155061642755473662494278381719946063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_04b49b8304759611
  have hBridge46 : q11EdgeS000G014082P02AtanPositive.hi = N3.frac (68439208009441715490956523579598881448223103815940749859937472942471354881440140723372906404518424054528742775724732675138921701384839143266267101724879884447242353841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_98623b07a21f7a8d
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68439208009401749120697868141645521504534319098309135721787816832493356990321210920975956251637437917159355436398481098100030557027155061642755473662494278381719946063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68439208009401749120697868141645521504534319098309135721787816832493356990321210920975956251637437917159355436398481098100030557027155061642755473662494278381719946063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082P02AtanShifted.hi) = q11EdgeS000G014082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68439208009441715490956523579598881448223103815940749859937472942471354881440140723372906404518424054528742775724732675138921701384839143266267101724879884447242353841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68439208009441715490956523579598881448223103815940749859937472942471354881440140723372906404518424054528742775724732675138921701384839143266267101724879884447242353841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082P02AtanShifted.lo) = q11EdgeS000G014082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G014082P02AtanValue_exact : atanI q11EdgeS000G014082P02AtanArgument = q11EdgeS000G014082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G014082P02AtanArgument q11EdgeS000G014082P02AtanMagnitude q11EdgeS000G014082P02AtanPositive q11EdgeS000G014082P02AtanValue
    q11EdgeS000G014082P02AtanMagnitude_exact q11EdgeS000G014082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P02AtanArgument = N3.frac (9531597868017068657989) (127344827550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt7 : (0 : Int) * 127344827550000000000 ≤ (9531597868017068657989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531597868017068657989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G014082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082P02AtanPositive.lo = N3.frac (68439208009401749120697868141645521504534319098309135721787816832493356990321210920975956251637437917159355436398481098100030557027155061642755473662494278381719946063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_04b49b8304759611
  have hBridge10 : q11EdgeS000G014082P02AtanPositive.hi = N3.frac (68439208009441715490956523579598881448223103815940749859937472942471354881440140723372906404518424054528742775724732675138921701384839143266267101724879884447242353841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_98623b07a21f7a8d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1712419915612 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68439208009401749120697868141645521504534319098309135721787816832493356990321210920975956251637437917159355436398481098100030557027155061642755473662494278381719946063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11638375227793664658380986355621969849564632029705204956405849397290422000674983456977509604061416393643184990312827895591268559836530111504869436571384978296052645888 rfl
  have hInt13 : (68439208009401749120697868141645521504534319098309135721787816832493356990321210920975956251637437917159355436398481098100030557027155061642755473662494278381719946063 : Int) * 1099511627776 < ((1712419915612 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32305113350013794736176528399388397726199619012902178009360002242186099866555123529997236774843269806636316294800847519510435835311451392126955869028615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G014082P02AtanPositive.lo) = N3.frac (1712419915612) 1099511627776 := root129_rdn_cert (1712419915612 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1712419915614 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68439208009441715490956523579598881448223103815940749859937472942471354881440140723372906404518424054528742775724732675138921701384839143266267101724879884447242353841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11638375469378760001036433254302985112168969542361552167172534567483621173993565562107887124262546247816214303717420671278186724119467572010522733866226466087675887615 rfl
  have hInt17 : (68439208009441715490956523579598881448223103815940749859937472942471354881440140723372906404518424054528742775724732675138921701384839143266267101724879884447242353841 : Int) * 1099511627776 ≤ (1712419915614 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32305113108428699393521081500707382463595281500245830798593317071992900693236541424866859254642139952463286981396254743823517671028513931621302571733773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G014082P02AtanPositive.hi) = N3.frac (1712419915614) 1099511627776 := root129_rup_cert (1712419915614 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G014082P02AtanValue.lo = N3.frac (428104978903) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G014082P02AtanValue.hi = N3.frac (856209957807) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1712419915612 : Int) * 274877906944 = (428104978903 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G014082P02AtanPositive.lo) = q11EdgeS000G014082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1712419915614 : Int) * 549755813888 = (856209957807 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G014082P02AtanPositive.hi) = q11EdgeS000G014082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G014082P02 : EV := ⟨⟨((-175023415399 : Rat) / 274877906944), ((-700093661593 : Rat) / 1099511627776)⟩, ⟨((1418677888857 : Rat) / 2199023255552), ((1418677888859 : Rat) / 2199023255552)⟩, ⟨((428104978903 : Rat) / 274877906944), ((856209957807 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G014082P02AtU_exact : edge q11EdgeS000G014082P02U q11EdgeS000G014082Y = q11EdgeS000G014082P02 := by
  refine q11Edge082_exact q11EdgeS000G014082P02U q11EdgeS000G014082Y q11EdgeS000G014082P02LogArgument q11EdgeS000G014082P02AtanArgument q11EdgeS000G014082P02LogValue q11EdgeS000G014082P02AtanValue q11EdgeS000G014082P02
    q11EdgeS000G014082P02LogArgument_exact q11EdgeS000G014082P02AtanArgument_exact q11EdgeS000G014082P02LogValue_exact q11EdgeS000G014082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P02U = N3.frac (9531597868017068657989) (5000618474289343805000) := rfl
  have hBridge5 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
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
  have hInt17 : 0 < (5000618474289343805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000618474289343804999 rfl
  have hInt18 : (0 : Int) * 5000618474289343805000 ≤ (9531597868017068657989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531597868017068657989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G014082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000123694857868761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000123694857868760 rfl
  have hInt22 : (0 : Int) * 1000123694857868761 ≤ (25468965510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25468965510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G014082P02LogValue.lo = N3.frac (1418677888857) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G014082P02LogValue.hi = N3.frac (1418677888859) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1418677888857 : Int) * (2199023255552 : Int) = (1418677888857 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P02LogValue.lo) = N3.frac (1418677888857) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1418677888859 : Int) * (2199023255552 : Int) = (1418677888859 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P02LogValue.hi) = N3.frac (1418677888859) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G014082P02AtanValue.lo = N3.frac (428104978903) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G014082P02AtanValue.hi = N3.frac (856209957807) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1418677888857 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780345366695 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P02LogValue.lo) - (1 : Rat)) = N3.frac (-780345366695) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2199295263421045604738580611072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9531597868017068657989 : Int) * (-780345366695 : Int) * (2199295263421045604738580611072000 : Int) = (-1487587646701411930887483549255271 : Int) * 5000618474289343805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P02LogValue.lo) - (1 : Rat))) = N3.frac (-1487587646701411930887483549255271) (2199295263421045604738580611072000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147749280684614848377520128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25468965510000000 : Int) * (428104978903 : Int) * (2147749280684614848377520128 : Int) = (85182741737029567465078125 : Int) * 1000123694857868761 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G014082Y * q11EdgeS000G014082P02AtanValue.lo) = N3.frac (85182741737029567465078125) (2147749280684614848377520128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2199295263421045604738580611072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147749280684614848377520128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2199295263421045604738580611072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1487587646701411930887483549255271 : Int) * 2147749280684614848377520128 + (85182741737029567465078125 : Int) * 2199295263421045604738580611072000) * (2199295263421045604738580611072000 : Int) = (-1400360519162693653803243549255271 : Int) * 2199295263421045604738580611072000 * 2147749280684614848377520128 := rfl
  have hBridge57 : ((q11EdgeS000G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P02AtanValue.lo)) = N3.frac (-1400360519162693653803243549255271) (2199295263421045604738580611072000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1418677888859 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780345366693 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P02LogValue.hi) - (1 : Rat)) = N3.frac (-780345366693) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (646851548065013413158406062080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9531597868017068657989 : Int) * (-780345366693 : Int) * (646851548065013413158406062080000 : Int) = (-437525778440470379923610800527081 : Int) * 5000618474289343805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P02LogValue.hi) - (1 : Rat))) = N3.frac (-437525778440470379923610800527081) (646851548065013413158406062080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295498561369229696755040256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25468965510000000 : Int) * (856209957807 : Int) * (4295498561369229696755040256 : Int) = (170365483474258111223203125 : Int) * 1000123694857868761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G014082Y * q11EdgeS000G014082P02AtanValue.hi) = N3.frac (170365483474258111223203125) (4295498561369229696755040256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (646851548065013413158406062080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295498561369229696755040256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10996476317105228023692903055360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-437525778440470379923610800527081 : Int) * 4295498561369229696755040256 + (170365483474258111223203125 : Int) * 646851548065013413158406062080000) * (10996476317105228023692903055360000 : Int) = (-7001802595793895693969983608960377 : Int) * 646851548065013413158406062080000 * 4295498561369229696755040256 := rfl
  have hBridge77 : ((q11EdgeS000G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P02AtanValue.hi)) = N3.frac (-7001802595793895693969983608960377) (10996476317105228023692903055360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2199295263421045604738580611072000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-700093661596 : Int) * 2199295263421045604738580611072000 ≤ (-1400360519162693653803243549255271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1361439002305700302973009032904704 rfl
  have hInt80 : (-1400360519162693653803243549255271 : Int) * 1099511627776 < ((-700093661596 : Int)+1) * 2199295263421045604738580611072000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 837856261115345301765571578167295 rfl
  have hBridge81 : (rdn ((q11EdgeS000G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P02AtanValue.lo))) = N3.frac (-700093661596) 1099511627776 := root129_rdn_cert (-700093661596 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10996476317105228023692903055360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-700093661593 : Int)-1) * 10996476317105228023692903055360000 < (-7001802595793895693969983608960377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6334516226170860246589313487208447 rfl
  have hInt84 : (-7001802595793895693969983608960377 : Int) * 1099511627776 ≤ (-700093661593 : Int) * 10996476317105228023692903055360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4661960090934367777103589568151552 rfl
  have hBridge85 : (rup ((q11EdgeS000G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P02AtanValue.hi))) = N3.frac (-700093661593) 1099511627776 := root129_rup_cert (-700093661593 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G014082P02.g.lo = N3.frac (-175023415399) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-700093661596 : Int) * 274877906944 = (-175023415399 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P02AtanValue.lo))) = q11EdgeS000G014082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G014082P02.g.hi = N3.frac (-700093661593) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-700093661593 : Int) * 1099511627776 = (-700093661593 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P02AtanValue.hi))) = q11EdgeS000G014082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G014082P02.l.lo = N3.frac (1418677888857) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1418677888857 : Int) * 2199023255552 = (1418677888857 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P02LogValue.lo) = q11EdgeS000G014082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G014082P02.l.hi = N3.frac (1418677888859) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1418677888859 : Int) * 2199023255552 = (1418677888859 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P02LogValue.hi) = q11EdgeS000G014082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G014082P02.a.lo = N3.frac (428104978903) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (428104978903 : Int) * 274877906944 = (428104978903 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G014082P02AtanValue.lo = q11EdgeS000G014082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G014082P02.a.hi = N3.frac (856209957807) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (856209957807 : Int) * 549755813888 = (856209957807 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G014082P02AtanValue.hi = q11EdgeS000G014082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G014082P02_exact : edge (q11EdgeS000G014082X - pinnedEdge 2) q11EdgeS000G014082Y = q11EdgeS000G014082P02 := by
  rw [q11EdgeS000G014082P02U_exact]
  exact q11EdgeS000G014082P02AtU_exact

end Li2Lean.P0.Q11Data
end
