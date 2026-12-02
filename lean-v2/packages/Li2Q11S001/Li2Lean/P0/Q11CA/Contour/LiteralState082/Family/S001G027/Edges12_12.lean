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
def q11EdgeS001G027082F03U : Rat := ((1848560818531686524229 : Rat) / 313339100403512605000)
def q11EdgeS001G027082F03LogArgument : Rat := ((3418552201818682767792020928690715004044441 : Rat) / 98181391841682553141533422393886025000000)
def q11EdgeS001G027082F03AtanArgument : Rat := ((1848560818531686524229 : Rat) / 37082367887500000000)
theorem q11EdgeS001G027082F03U_exact : q11EdgeS001G027082X + frequencyEdge 3 = q11EdgeS001G027082F03U := by
  have hBridge1 : q11EdgeS001G027082X = N3.frac (751873967119392406729) (313339100403512605000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751873967119392406729 : Int) * 2 + (7 : Int) * 313339100403512605000) * (313339100403512605000 : Int) = (1848560818531686524229 : Int) * 313339100403512605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G027082X + frequencyEdge 3) = N3.frac (1848560818531686524229) (313339100403512605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G027082F03U = N3.frac (1848560818531686524229) (313339100403512605000) := rfl
  have hInt9 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1848560818531686524229 : Int) * 313339100403512605000 = (1848560818531686524229 : Int) * 313339100403512605000 := rfl
  have hBridge12 : (q11EdgeS001G027082X + frequencyEdge 3) = q11EdgeS001G027082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G027082F03LogArgument_exact : q11EdgeS001G027082F03U ^ 2 + q11EdgeS001G027082Y ^ 2 = q11EdgeS001G027082F03LogArgument := by
  have hBridge1 : q11EdgeS001G027082F03U = N3.frac (1848560818531686524229) (313339100403512605000) := rfl
  have hInt2 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848560818531686524229 : Int) * (1848560818531686524229 : Int) * (98181391841682553141533422393886025000000 : Int) = (3417177099810538876579364678690715004044441 : Int) * 313339100403512605000 * 313339100403512605000 := rfl
  have hBridge6 : (q11EdgeS001G027082F03U * q11EdgeS001G027082F03U) = N3.frac (3417177099810538876579364678690715004044441) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F03U ^ 2) = (q11EdgeS001G027082F03U * q11EdgeS001G027082F03U) := pow_two q11EdgeS001G027082F03U
  have hBridge8 : (q11EdgeS001G027082F03U ^ 2) = N3.frac (3417177099810538876579364678690715004044441) (98181391841682553141533422393886025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3417177099810538876579364678690715004044441 : Int) * 3927255673667302125661336895755441 + (55004080325755648506250000000000 : Int) * 98181391841682553141533422393886025000000) * (98181391841682553141533422393886025000000 : Int) = (3418552201818682767792020928690715004044441 : Int) * 98181391841682553141533422393886025000000 * 3927255673667302125661336895755441 := rfl
  have hBridge21 : ((q11EdgeS001G027082F03U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = N3.frac (3418552201818682767792020928690715004044441) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G027082F03LogArgument = N3.frac (3418552201818682767792020928690715004044441) (98181391841682553141533422393886025000000) := rfl
  have hInt23 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3418552201818682767792020928690715004044441 : Int) * 98181391841682553141533422393886025000000 = (3418552201818682767792020928690715004044441 : Int) * 98181391841682553141533422393886025000000 := rfl
  have hBridge26 : ((q11EdgeS001G027082F03U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = q11EdgeS001G027082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G027082F03AtanArgument_exact : q11EdgeS001G027082F03U / q11EdgeS001G027082Y = q11EdgeS001G027082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G027082F03U = N3.frac (1848560818531686524229) (313339100403512605000) := rfl
  have hBridge2 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7416473577500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1848560818531686524229 : Int) * 62667820080702521 * (37082367887500000000 : Int) = (1848560818531686524229 : Int) * 313339100403512605000 * (7416473577500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G027082F03U / q11EdgeS001G027082Y) = N3.frac (1848560818531686524229) (37082367887500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G027082F03AtanArgument = N3.frac (1848560818531686524229) (37082367887500000000) := rfl
  have hInt10 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1848560818531686524229 : Int) * 37082367887500000000 = (1848560818531686524229 : Int) * 37082367887500000000 := rfl
  have hBridge13 : (q11EdgeS001G027082F03U / q11EdgeS001G027082Y) = q11EdgeS001G027082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G027082F03LogK : Int := 5
def q11EdgeS001G027082F03LogDown : Rat := ((1196362742965 : Rat) / 1099511627776)
def q11EdgeS001G027082F03LogUp : Rat := ((598181371483 : Rat) / 549755813888)
def q11EdgeS001G027082F03LogY : Rat := ((96851115189 : Rat) / 2295874370741)
theorem q11EdgeS001G027082F03LogK_exact : logRed q11EdgeS001G027082F03LogArgument = q11EdgeS001G027082F03LogK := by
  have hBridge1 : q11EdgeS001G027082F03LogArgument = N3.frac (3418552201818682767792020928690715004044441) (98181391841682553141533422393886025000000) := rfl
  have hInt2 : (98181391841682553141533422393886025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-36805051469430636184858950602578560954839 : Int) * 3418552201818682767792020928690715004044441 + (1281505460237890287319902920090771852284470 : Int) * 98181391841682553141533422393886025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G027082F03LogArgument.num = (3418552201818682767792020928690715004044441 : Int) ∧ q11EdgeS001G027082F03LogArgument.den = (98181391841682553141533422393886025000000 : Nat) := N3.canonical hInt2 (-36805051469430636184858950602578560954839) (1281505460237890287319902920090771852284470) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3418552201818682767792020928690715004044441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3418552201818682767792020928690715004044441 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3418552201818682767792020928690715004044441 = 141 := N3.log2 hInt5 hInt6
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
  have hInt21 : (3418552201818682767792020928690715004044441 : Int) * 1 * (3141804538933841700529069516604352800000000 : Int) = (3418552201818682767792020928690715004044441 : Int) * 98181391841682553141533422393886025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G027082F03LogArgument / pow2z (5 : Int)) = N3.frac (3418552201818682767792020928690715004044441) (3141804538933841700529069516604352800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3141804538933841700529069516604352800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3141804538933841700529069516604352799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3418552201818682767792020928690715004044441 : Int) * 3 ≤ (4 : Int) * 3141804538933841700529069516604352800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2311561550279318498740215280345266187866677 rfl
  have hBridge42 : (q11EdgeS001G027082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3141804538933841700529069516604352800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3141804538933841700529069516604352799999999 rfl
  have hInt45 : (2 : Int) * 3141804538933841700529069516604352800000000 ≤ (3418552201818682767792020928690715004044441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3972047527588364902317923752863439412133323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G027082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G027082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G027082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3418552201818682767792020928690715004044441 : Int) - (Nat.log2 98181391841682553141533422393886025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G027082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G027082F03LogDown_exact : rdn (q11EdgeS001G027082F03LogArgument / pow2z q11EdgeS001G027082F03LogK) = q11EdgeS001G027082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G027082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G027082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F03LogArgument = N3.frac (3418552201818682767792020928690715004044441) (98181391841682553141533422393886025000000) := rfl
  have hInt10 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3141804538933841700529069516604352800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3418552201818682767792020928690715004044441 : Int) * 1 * (3141804538933841700529069516604352800000000 : Int) = (3418552201818682767792020928690715004044441 : Int) * 98181391841682553141533422393886025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F03LogArgument / pow2z q11EdgeS001G027082F03LogK) = N3.frac (3418552201818682767792020928690715004044441) (3141804538933841700529069516604352800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3141804538933841700529069516604352800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1196362742965 : Int) * 3141804538933841700529069516604352800000000 ≤ (3418552201818682767792020928690715004044441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110764113108258125437146087631695353993216 rfl
  have hInt18 : (3418552201818682767792020928690715004044441 : Int) * 1099511627776 < ((1196362742965 : Int)+1) * 3141804538933841700529069516604352800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3031040425825583575091923428972657446006783 rfl
  have hBridge19 : (rdn (q11EdgeS001G027082F03LogArgument / pow2z q11EdgeS001G027082F03LogK)) = N3.frac (1196362742965) 1099511627776 := root129_rdn_cert (1196362742965 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082F03LogDown = N3.frac (1196362742965) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196362742965 : Int) * 1099511627776 = (1196362742965 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G027082F03LogArgument / pow2z q11EdgeS001G027082F03LogK)) = q11EdgeS001G027082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082F03LogUp_exact : rup (q11EdgeS001G027082F03LogArgument / pow2z q11EdgeS001G027082F03LogK) = q11EdgeS001G027082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G027082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G027082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F03LogArgument = N3.frac (3418552201818682767792020928690715004044441) (98181391841682553141533422393886025000000) := rfl
  have hInt10 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3141804538933841700529069516604352800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3418552201818682767792020928690715004044441 : Int) * 1 * (3141804538933841700529069516604352800000000 : Int) = (3418552201818682767792020928690715004044441 : Int) * 98181391841682553141533422393886025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F03LogArgument / pow2z q11EdgeS001G027082F03LogK) = N3.frac (3418552201818682767792020928690715004044441) (3141804538933841700529069516604352800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3141804538933841700529069516604352800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1196362742966 : Int)-1) * 3141804538933841700529069516604352800000000 < (3418552201818682767792020928690715004044441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110764113108258125437146087631695353993215 rfl
  have hInt18 : (3418552201818682767792020928690715004044441 : Int) * 1099511627776 ≤ (1196362742966 : Int) * 3141804538933841700529069516604352800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3031040425825583575091923428972657446006784 rfl
  have hBridge19 : (rup (q11EdgeS001G027082F03LogArgument / pow2z q11EdgeS001G027082F03LogK)) = N3.frac (1196362742966) 1099511627776 := root129_rup_cert (1196362742966 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082F03LogUp = N3.frac (598181371483) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196362742966 : Int) * 549755813888 = (598181371483 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G027082F03LogArgument / pow2z q11EdgeS001G027082F03LogK)) = q11EdgeS001G027082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082F03LogY_exact : logCoordinate q11EdgeS001G027082F03LogDown = q11EdgeS001G027082F03LogY := by
  have hBridge1 : q11EdgeS001G027082F03LogDown = N3.frac (1196362742965) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1196362742965 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (96851115189 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G027082F03LogDown - (1 : Rat)) = N3.frac (96851115189) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1196362742965 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2295874370741 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G027082F03LogDown + (1 : Rat)) = N3.frac (2295874370741) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96851115189 : Int) * 1099511627776 * (2295874370741 : Int) = (96851115189 : Int) * 1099511627776 * (2295874370741 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G027082F03LogDown - (1 : Rat)) / (q11EdgeS001G027082F03LogDown + (1 : Rat))) = N3.frac (96851115189) (2295874370741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G027082F03LogDown = ((q11EdgeS001G027082F03LogDown - (1 : Rat)) / (q11EdgeS001G027082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G027082F03LogDown = N3.frac (96851115189) (2295874370741) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G027082F03LogY = N3.frac (96851115189) (2295874370741) := rfl
  have hInt23 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96851115189 : Int) * 2295874370741 = (96851115189 : Int) * 2295874370741 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G027082F03LogDown = q11EdgeS001G027082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G027082F03LogH0 : Rat := ((223924547860607497433057036802962981954529627427302451754028481369537531069489509900207166254907551003131499210645583485140596 : Rat) / 223791655596534697659812468019790462902397992038613910052071072888603988732375636178049085634378516438205256855552212339617055)
def q11EdgeS001G027082F03LogH1 : Rat := ((42502228687867384227929333719729580995709962955442535111263302729215548279331334864439511171674446263 : Rat) / 127370514752824276476995571314849590203902763594098455756633158821475896725058789920953698083945048965)
def q11EdgeS001G027082F03LogH2 : Rat := ((1612998104500052722669318388466401735677783707082431369634486104856573594016 : Rat) / 8054737829530204628665676160926466625267116836596613358882473955364134514255)
def q11EdgeS001G027082F03LogH3 : Rat := ((43720859582036777820877033241917708464622534828673 : Rat) / 305622388172187307255582364029825872016223027270171)
def q11EdgeS001G027082F03LogH4 : Rat := ((58065851635099386404331380 : Rat) / 521832873496312888972019019)
def q11EdgeS001G027082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082F03LogP1 : Rat := ((9380138513352946505721 : Rat) / 5271039126225382716889081)
def q11EdgeS001G027082F03LogP2 : Rat := ((87986998529687225391809225101646663885729841 : Rat) / 27783853470198846114143851275438715637838457024561)
def q11EdgeS001G027082F03LogP3 : Rat := ((825330233582648220421753098009733022766379623739131744416766920361 : Rat) / 146449778718730993248466839289572120459402124301756606525135890097529718441)
def q11EdgeS001G027082F03LogP4 : Rat := ((7741711910263181962917891754073577124538365020247375370101089402264985098858517237885281 : Rat) / 771942513653480463496942856453633880023653112691505792464443386796823616515507817702749685357242721)
def q11EdgeS001G027082F03LogP5 : Rat := ((72618330048742883263319092290441349113390503586115245275355583957340554800238740914714354388798007448408192601 : Rat) / 4068939192664267230178408509450735689134508946156616546401292234338254340588647930509983375170518480694641033737312951629401)
def q11EdgeS001G027082F03LogP6 : Rat := ((681169994465588672374920634058325367742729451315048463915468098280598694972015229193488740778715832098841265355564745075192116370321 : Rat) / 21447537686765273322489175564566714834604337825794789992702680211113233413157964640135399520864354842364053494841594078308353491439940959180735470481)
theorem q11EdgeS001G027082F03LogH6_exact : hsum (q11EdgeS001G027082F03LogY ^ 2) 6 0 = q11EdgeS001G027082F03LogH6 := by
  have hBridge1 : q11EdgeS001G027082F03LogY = N3.frac (96851115189) (2295874370741) := rfl
  have hInt2 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96851115189 : Int) * (96851115189 : Int) * (5271039126225382716889081 : Int) = (9380138513352946505721 : Int) * 2295874370741 * 2295874370741 := rfl
  have hBridge6 : (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) = N3.frac (9380138513352946505721) (5271039126225382716889081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F03LogY ^ 2) = (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) := pow_two q11EdgeS001G027082F03LogY
  have hBridge8 : (q11EdgeS001G027082F03LogY ^ 2) = N3.frac (9380138513352946505721) (5271039126225382716889081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G027082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G027082F03LogH5_exact : hsum (q11EdgeS001G027082F03LogY ^ 2) 5 1 = q11EdgeS001G027082F03LogH5 := by
  have hBridge1 : q11EdgeS001G027082F03LogY = N3.frac (96851115189) (2295874370741) := rfl
  have hInt2 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96851115189 : Int) * (96851115189 : Int) * (5271039126225382716889081 : Int) = (9380138513352946505721 : Int) * 2295874370741 * 2295874370741 := rfl
  have hBridge6 : (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) = N3.frac (9380138513352946505721) (5271039126225382716889081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F03LogY ^ 2) = (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) := pow_two q11EdgeS001G027082F03LogY
  have hBridge8 : (q11EdgeS001G027082F03LogY ^ 2) = N3.frac (9380138513352946505721) (5271039126225382716889081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9380138513352946505721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5271039126225382716889081 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G027082F03LogY ^ 2) * q11EdgeS001G027082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082F03LogY ^ 2) * q11EdgeS001G027082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082F03LogY ^ 2) * q11EdgeS001G027082F03LogH6)) = q11EdgeS001G027082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F03LogY ^ 2) 5 0 q11EdgeS001G027082F03LogH6 q11EdgeS001G027082F03LogH5 q11EdgeS001G027082F03LogH6_exact hBridge32
theorem q11EdgeS001G027082F03LogH4_exact : hsum (q11EdgeS001G027082F03LogY ^ 2) 4 2 = q11EdgeS001G027082F03LogH4 := by
  have hBridge1 : q11EdgeS001G027082F03LogY = N3.frac (96851115189) (2295874370741) := rfl
  have hInt2 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96851115189 : Int) * (96851115189 : Int) * (5271039126225382716889081 : Int) = (9380138513352946505721 : Int) * 2295874370741 * 2295874370741 := rfl
  have hBridge6 : (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) = N3.frac (9380138513352946505721) (5271039126225382716889081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F03LogY ^ 2) = (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) := pow_two q11EdgeS001G027082F03LogY
  have hBridge8 : (q11EdgeS001G027082F03LogY ^ 2) = N3.frac (9380138513352946505721) (5271039126225382716889081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F03LogH4 = N3.frac (58065851635099386404331380) (521832873496312888972019019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57981430388479209885779891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9380138513352946505721 : Int) * (1 : Int) * (57981430388479209885779891 : Int) = (9380138513352946505721 : Int) * 5271039126225382716889081 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G027082F03LogY ^ 2) * q11EdgeS001G027082F03LogH5) = N3.frac (9380138513352946505721) (57981430388479209885779891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57981430388479209885779891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (521832873496312888972019019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57981430388479209885779891 + (9380138513352946505721 : Int) * 9) * (521832873496312888972019019 : Int) = (58065851635099386404331380 : Int) * 9 * 57981430388479209885779891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082F03LogY ^ 2) * q11EdgeS001G027082F03LogH5)) = N3.frac (58065851635099386404331380) (521832873496312888972019019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (521832873496312888972019019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (521832873496312888972019019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58065851635099386404331380 : Int) * 521832873496312888972019019 = (58065851635099386404331380 : Int) * 521832873496312888972019019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082F03LogY ^ 2) * q11EdgeS001G027082F03LogH5)) = q11EdgeS001G027082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F03LogY ^ 2) 4 1 q11EdgeS001G027082F03LogH5 q11EdgeS001G027082F03LogH4 q11EdgeS001G027082F03LogH5_exact hBridge32
theorem q11EdgeS001G027082F03LogH3_exact : hsum (q11EdgeS001G027082F03LogY ^ 2) 3 3 = q11EdgeS001G027082F03LogH3 := by
  have hBridge1 : q11EdgeS001G027082F03LogY = N3.frac (96851115189) (2295874370741) := rfl
  have hInt2 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96851115189 : Int) * (96851115189 : Int) * (5271039126225382716889081 : Int) = (9380138513352946505721 : Int) * 2295874370741 * 2295874370741 := rfl
  have hBridge6 : (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) = N3.frac (9380138513352946505721) (5271039126225382716889081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F03LogY ^ 2) = (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) := pow_two q11EdgeS001G027082F03LogY
  have hBridge8 : (q11EdgeS001G027082F03LogY ^ 2) = N3.frac (9380138513352946505721) (5271039126225382716889081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F03LogH3 = N3.frac (43720859582036777820877033241917708464622534828673) (305622388172187307255582364029825872016223027270171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F03LogH4 = N3.frac (58065851635099386404331380) (521832873496312888972019019) := rfl
  have hInt19 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (521832873496312888972019019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (305622388172187307255582364029825872016223027270171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9380138513352946505721 : Int) * (58065851635099386404331380 : Int) * (305622388172187307255582364029825872016223027270171 : Int) = (60518414581448212936695523371155319447816647220 : Int) * 5271039126225382716889081 * 521832873496312888972019019 := rfl
  have hBridge23 : ((q11EdgeS001G027082F03LogY ^ 2) * q11EdgeS001G027082F03LogH4) = N3.frac (60518414581448212936695523371155319447816647220) (305622388172187307255582364029825872016223027270171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (305622388172187307255582364029825872016223027270171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (305622388172187307255582364029825872016223027270171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 305622388172187307255582364029825872016223027270171 + (60518414581448212936695523371155319447816647220 : Int) * 7) * (305622388172187307255582364029825872016223027270171 : Int) = (43720859582036777820877033241917708464622534828673 : Int) * 7 * 305622388172187307255582364029825872016223027270171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082F03LogY ^ 2) * q11EdgeS001G027082F03LogH4)) = N3.frac (43720859582036777820877033241917708464622534828673) (305622388172187307255582364029825872016223027270171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (305622388172187307255582364029825872016223027270171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (305622388172187307255582364029825872016223027270171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43720859582036777820877033241917708464622534828673 : Int) * 305622388172187307255582364029825872016223027270171 = (43720859582036777820877033241917708464622534828673 : Int) * 305622388172187307255582364029825872016223027270171 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082F03LogY ^ 2) * q11EdgeS001G027082F03LogH4)) = q11EdgeS001G027082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F03LogY ^ 2) 3 2 q11EdgeS001G027082F03LogH4 q11EdgeS001G027082F03LogH3 q11EdgeS001G027082F03LogH4_exact hBridge32
theorem q11EdgeS001G027082F03LogH2_exact : hsum (q11EdgeS001G027082F03LogY ^ 2) 2 4 = q11EdgeS001G027082F03LogH2 := by
  have hBridge1 : q11EdgeS001G027082F03LogY = N3.frac (96851115189) (2295874370741) := rfl
  have hInt2 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96851115189 : Int) * (96851115189 : Int) * (5271039126225382716889081 : Int) = (9380138513352946505721 : Int) * 2295874370741 * 2295874370741 := rfl
  have hBridge6 : (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) = N3.frac (9380138513352946505721) (5271039126225382716889081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F03LogY ^ 2) = (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) := pow_two q11EdgeS001G027082F03LogY
  have hBridge8 : (q11EdgeS001G027082F03LogY ^ 2) = N3.frac (9380138513352946505721) (5271039126225382716889081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F03LogH2 = N3.frac (1612998104500052722669318388466401735677783707082431369634486104856573594016) (8054737829530204628665676160926466625267116836596613358882473955364134514255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F03LogH3 = N3.frac (43720859582036777820877033241917708464622534828673) (305622388172187307255582364029825872016223027270171) := rfl
  have hInt19 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (305622388172187307255582364029825872016223027270171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1610947565906040925733135232185293325053423367319322671776494791072826902851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9380138513352946505721 : Int) * (43720859582036777820877033241917708464622534828673 : Int) * (1610947565906040925733135232185293325053423367319322671776494791072826902851 : Int) = (410107718802359387236631256221682124872067952621739571598262756749338233 : Int) * 5271039126225382716889081 * 305622388172187307255582364029825872016223027270171 := rfl
  have hBridge23 : ((q11EdgeS001G027082F03LogY ^ 2) * q11EdgeS001G027082F03LogH3) = N3.frac (410107718802359387236631256221682124872067952621739571598262756749338233) (1610947565906040925733135232185293325053423367319322671776494791072826902851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1610947565906040925733135232185293325053423367319322671776494791072826902851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8054737829530204628665676160926466625267116836596613358882473955364134514255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1610947565906040925733135232185293325053423367319322671776494791072826902851 + (410107718802359387236631256221682124872067952621739571598262756749338233 : Int) * 5) * (8054737829530204628665676160926466625267116836596613358882473955364134514255 : Int) = (1612998104500052722669318388466401735677783707082431369634486104856573594016 : Int) * 5 * 1610947565906040925733135232185293325053423367319322671776494791072826902851 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082F03LogY ^ 2) * q11EdgeS001G027082F03LogH3)) = N3.frac (1612998104500052722669318388466401735677783707082431369634486104856573594016) (8054737829530204628665676160926466625267116836596613358882473955364134514255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8054737829530204628665676160926466625267116836596613358882473955364134514255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8054737829530204628665676160926466625267116836596613358882473955364134514255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1612998104500052722669318388466401735677783707082431369634486104856573594016 : Int) * 8054737829530204628665676160926466625267116836596613358882473955364134514255 = (1612998104500052722669318388466401735677783707082431369634486104856573594016 : Int) * 8054737829530204628665676160926466625267116836596613358882473955364134514255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082F03LogY ^ 2) * q11EdgeS001G027082F03LogH3)) = q11EdgeS001G027082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F03LogY ^ 2) 2 3 q11EdgeS001G027082F03LogH3 q11EdgeS001G027082F03LogH2 q11EdgeS001G027082F03LogH3_exact hBridge32
theorem q11EdgeS001G027082F03LogH1_exact : hsum (q11EdgeS001G027082F03LogY ^ 2) 1 5 = q11EdgeS001G027082F03LogH1 := by
  have hBridge1 : q11EdgeS001G027082F03LogY = N3.frac (96851115189) (2295874370741) := rfl
  have hInt2 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96851115189 : Int) * (96851115189 : Int) * (5271039126225382716889081 : Int) = (9380138513352946505721 : Int) * 2295874370741 * 2295874370741 := rfl
  have hBridge6 : (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) = N3.frac (9380138513352946505721) (5271039126225382716889081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F03LogY ^ 2) = (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) := pow_two q11EdgeS001G027082F03LogY
  have hBridge8 : (q11EdgeS001G027082F03LogY ^ 2) = N3.frac (9380138513352946505721) (5271039126225382716889081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F03LogH1 = N3.frac (42502228687867384227929333719729580995709962955442535111263302729215548279331334864439511171674446263) (127370514752824276476995571314849590203902763594098455756633158821475896725058789920953698083945048965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F03LogH2 = N3.frac (1612998104500052722669318388466401735677783707082431369634486104856573594016) (8054737829530204628665676160926466625267116836596613358882473955364134514255) := rfl
  have hInt19 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8054737829530204628665676160926466625267116836596613358882473955364134514255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42456838250941425492331857104949863401300921198032818585544386273825298908352929973651232694648349655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9380138513352946505721 : Int) * (1612998104500052722669318388466401735677783707082431369634486104856573594016 : Int) * (42456838250941425492331857104949863401300921198032818585544386273825298908352929973651232694648349655 : Int) = (15130145641986245199158871593239198136347252469905508572972151796749790326134963596092825675365536 : Int) * 5271039126225382716889081 * 8054737829530204628665676160926466625267116836596613358882473955364134514255 := rfl
  have hBridge23 : ((q11EdgeS001G027082F03LogY ^ 2) * q11EdgeS001G027082F03LogH2) = N3.frac (15130145641986245199158871593239198136347252469905508572972151796749790326134963596092825675365536) (42456838250941425492331857104949863401300921198032818585544386273825298908352929973651232694648349655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42456838250941425492331857104949863401300921198032818585544386273825298908352929973651232694648349655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (127370514752824276476995571314849590203902763594098455756633158821475896725058789920953698083945048965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42456838250941425492331857104949863401300921198032818585544386273825298908352929973651232694648349655 + (15130145641986245199158871593239198136347252469905508572972151796749790326134963596092825675365536 : Int) * 3) * (127370514752824276476995571314849590203902763594098455756633158821475896725058789920953698083945048965 : Int) = (42502228687867384227929333719729580995709962955442535111263302729215548279331334864439511171674446263 : Int) * 3 * 42456838250941425492331857104949863401300921198032818585544386273825298908352929973651232694648349655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082F03LogY ^ 2) * q11EdgeS001G027082F03LogH2)) = N3.frac (42502228687867384227929333719729580995709962955442535111263302729215548279331334864439511171674446263) (127370514752824276476995571314849590203902763594098455756633158821475896725058789920953698083945048965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (127370514752824276476995571314849590203902763594098455756633158821475896725058789920953698083945048965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (127370514752824276476995571314849590203902763594098455756633158821475896725058789920953698083945048965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42502228687867384227929333719729580995709962955442535111263302729215548279331334864439511171674446263 : Int) * 127370514752824276476995571314849590203902763594098455756633158821475896725058789920953698083945048965 = (42502228687867384227929333719729580995709962955442535111263302729215548279331334864439511171674446263 : Int) * 127370514752824276476995571314849590203902763594098455756633158821475896725058789920953698083945048965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082F03LogY ^ 2) * q11EdgeS001G027082F03LogH2)) = q11EdgeS001G027082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F03LogY ^ 2) 1 4 q11EdgeS001G027082F03LogH2 q11EdgeS001G027082F03LogH1 q11EdgeS001G027082F03LogH2_exact hBridge32
theorem q11EdgeS001G027082F03LogH0_exact : hsum (q11EdgeS001G027082F03LogY ^ 2) 0 6 = q11EdgeS001G027082F03LogH0 := by
  have hBridge1 : q11EdgeS001G027082F03LogY = N3.frac (96851115189) (2295874370741) := rfl
  have hInt2 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96851115189 : Int) * (96851115189 : Int) * (5271039126225382716889081 : Int) = (9380138513352946505721 : Int) * 2295874370741 * 2295874370741 := rfl
  have hBridge6 : (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) = N3.frac (9380138513352946505721) (5271039126225382716889081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F03LogY ^ 2) = (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) := pow_two q11EdgeS001G027082F03LogY
  have hBridge8 : (q11EdgeS001G027082F03LogY ^ 2) = N3.frac (9380138513352946505721) (5271039126225382716889081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F03LogH0 = N3.frac (223924547860607497433057036802962981954529627427302451754028481369537531069489509900207166254907551003131499210645583485140596) (223791655596534697659812468019790462902397992038613910052071072888603988732375636178049085634378516438205256855552212339617055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F03LogH1 = N3.frac (42502228687867384227929333719729580995709962955442535111263302729215548279331334864439511171674446263) (127370514752824276476995571314849590203902763594098455756633158821475896725058789920953698083945048965) := rfl
  have hInt19 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (127370514752824276476995571314849590203902763594098455756633158821475896725058789920953698083945048965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (223791655596534697659812468019790462902397992038613910052071072888603988732375636178049085634378516438205256855552212339617055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9380138513352946505721 : Int) * (42502228687867384227929333719729580995709962955442535111263302729215548279331334864439511171674446263 : Int) * (223791655596534697659812468019790462902397992038613910052071072888603988732375636178049085634378516438205256855552212339617055 : Int) = (132892264072799773244568783172519052131635388688541701957408480933542337113873722158080620529034564926242355093371145523541 : Int) * 5271039126225382716889081 * 127370514752824276476995571314849590203902763594098455756633158821475896725058789920953698083945048965 := rfl
  have hBridge23 : ((q11EdgeS001G027082F03LogY ^ 2) * q11EdgeS001G027082F03LogH1) = N3.frac (132892264072799773244568783172519052131635388688541701957408480933542337113873722158080620529034564926242355093371145523541) (223791655596534697659812468019790462902397992038613910052071072888603988732375636178049085634378516438205256855552212339617055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (223791655596534697659812468019790462902397992038613910052071072888603988732375636178049085634378516438205256855552212339617055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (223791655596534697659812468019790462902397992038613910052071072888603988732375636178049085634378516438205256855552212339617055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 223791655596534697659812468019790462902397992038613910052071072888603988732375636178049085634378516438205256855552212339617055 + (132892264072799773244568783172519052131635388688541701957408480933542337113873722158080620529034564926242355093371145523541 : Int) * 1) * (223791655596534697659812468019790462902397992038613910052071072888603988732375636178049085634378516438205256855552212339617055 : Int) = (223924547860607497433057036802962981954529627427302451754028481369537531069489509900207166254907551003131499210645583485140596 : Int) * 1 * 223791655596534697659812468019790462902397992038613910052071072888603988732375636178049085634378516438205256855552212339617055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082F03LogY ^ 2) * q11EdgeS001G027082F03LogH1)) = N3.frac (223924547860607497433057036802962981954529627427302451754028481369537531069489509900207166254907551003131499210645583485140596) (223791655596534697659812468019790462902397992038613910052071072888603988732375636178049085634378516438205256855552212339617055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (223791655596534697659812468019790462902397992038613910052071072888603988732375636178049085634378516438205256855552212339617055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (223791655596534697659812468019790462902397992038613910052071072888603988732375636178049085634378516438205256855552212339617055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (223924547860607497433057036802962981954529627427302451754028481369537531069489509900207166254907551003131499210645583485140596 : Int) * 223791655596534697659812468019790462902397992038613910052071072888603988732375636178049085634378516438205256855552212339617055 = (223924547860607497433057036802962981954529627427302451754028481369537531069489509900207166254907551003131499210645583485140596 : Int) * 223791655596534697659812468019790462902397992038613910052071072888603988732375636178049085634378516438205256855552212339617055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082F03LogY ^ 2) * q11EdgeS001G027082F03LogH1)) = q11EdgeS001G027082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F03LogY ^ 2) 0 5 q11EdgeS001G027082F03LogH1 q11EdgeS001G027082F03LogH0 q11EdgeS001G027082F03LogH1_exact hBridge32
theorem q11EdgeS001G027082F03LogP0_exact : (q11EdgeS001G027082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G027082F03LogP0 := by
  have hBridge1 : q11EdgeS001G027082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G027082F03LogP1_exact : (q11EdgeS001G027082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G027082F03LogP1 := by
  have hBridge1 : q11EdgeS001G027082F03LogP1 = N3.frac (9380138513352946505721) (5271039126225382716889081) := rfl
  have hBridge2 : q11EdgeS001G027082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082F03LogY = N3.frac (96851115189) (2295874370741) := rfl
  have hInt4 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96851115189 : Int) * (96851115189 : Int) * (5271039126225382716889081 : Int) = (9380138513352946505721 : Int) * 2295874370741 * 2295874370741 := rfl
  have hBridge8 : (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) = N3.frac (9380138513352946505721) (5271039126225382716889081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F03LogY ^ 2) = (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) := pow_two q11EdgeS001G027082F03LogY
  have hBridge10 : (q11EdgeS001G027082F03LogY ^ 2) = N3.frac (9380138513352946505721) (5271039126225382716889081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9380138513352946505721 : Int) * (5271039126225382716889081 : Int) = (9380138513352946505721 : Int) * 1 * 5271039126225382716889081 := rfl
  have hBridge15 : (q11EdgeS001G027082F03LogP0 * (q11EdgeS001G027082F03LogY ^ 2)) = N3.frac (9380138513352946505721) (5271039126225382716889081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9380138513352946505721 : Int) * 5271039126225382716889081 = (9380138513352946505721 : Int) * 5271039126225382716889081 := rfl
  have hBridge19 : (q11EdgeS001G027082F03LogP0 * (q11EdgeS001G027082F03LogY ^ 2)) = q11EdgeS001G027082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F03LogY ^ 2) 0 q11EdgeS001G027082F03LogP0 q11EdgeS001G027082F03LogP1 q11EdgeS001G027082F03LogP0_exact hBridge19
theorem q11EdgeS001G027082F03LogP2_exact : (q11EdgeS001G027082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G027082F03LogP2 := by
  have hBridge1 : q11EdgeS001G027082F03LogP2 = N3.frac (87986998529687225391809225101646663885729841) (27783853470198846114143851275438715637838457024561) := rfl
  have hBridge2 : q11EdgeS001G027082F03LogP1 = N3.frac (9380138513352946505721) (5271039126225382716889081) := rfl
  have hBridge3 : q11EdgeS001G027082F03LogY = N3.frac (96851115189) (2295874370741) := rfl
  have hInt4 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96851115189 : Int) * (96851115189 : Int) * (5271039126225382716889081 : Int) = (9380138513352946505721 : Int) * 2295874370741 * 2295874370741 := rfl
  have hBridge8 : (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) = N3.frac (9380138513352946505721) (5271039126225382716889081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F03LogY ^ 2) = (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) := pow_two q11EdgeS001G027082F03LogY
  have hBridge10 : (q11EdgeS001G027082F03LogY ^ 2) = N3.frac (9380138513352946505721) (5271039126225382716889081) := hBridge9.trans hBridge8
  have hInt11 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27783853470198846114143851275438715637838457024561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9380138513352946505721 : Int) * (9380138513352946505721 : Int) * (27783853470198846114143851275438715637838457024561 : Int) = (87986998529687225391809225101646663885729841 : Int) * 5271039126225382716889081 * 5271039126225382716889081 := rfl
  have hBridge15 : (q11EdgeS001G027082F03LogP1 * (q11EdgeS001G027082F03LogY ^ 2)) = N3.frac (87986998529687225391809225101646663885729841) (27783853470198846114143851275438715637838457024561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27783853470198846114143851275438715637838457024561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27783853470198846114143851275438715637838457024561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87986998529687225391809225101646663885729841 : Int) * 27783853470198846114143851275438715637838457024561 = (87986998529687225391809225101646663885729841 : Int) * 27783853470198846114143851275438715637838457024561 := rfl
  have hBridge19 : (q11EdgeS001G027082F03LogP1 * (q11EdgeS001G027082F03LogY ^ 2)) = q11EdgeS001G027082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F03LogY ^ 2) 1 q11EdgeS001G027082F03LogP1 q11EdgeS001G027082F03LogP2 q11EdgeS001G027082F03LogP1_exact hBridge19
theorem q11EdgeS001G027082F03LogP3_exact : (q11EdgeS001G027082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G027082F03LogP3 := by
  have hBridge1 : q11EdgeS001G027082F03LogP3 = N3.frac (825330233582648220421753098009733022766379623739131744416766920361) (146449778718730993248466839289572120459402124301756606525135890097529718441) := rfl
  have hBridge2 : q11EdgeS001G027082F03LogP2 = N3.frac (87986998529687225391809225101646663885729841) (27783853470198846114143851275438715637838457024561) := rfl
  have hBridge3 : q11EdgeS001G027082F03LogY = N3.frac (96851115189) (2295874370741) := rfl
  have hInt4 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96851115189 : Int) * (96851115189 : Int) * (5271039126225382716889081 : Int) = (9380138513352946505721 : Int) * 2295874370741 * 2295874370741 := rfl
  have hBridge8 : (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) = N3.frac (9380138513352946505721) (5271039126225382716889081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F03LogY ^ 2) = (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) := pow_two q11EdgeS001G027082F03LogY
  have hBridge10 : (q11EdgeS001G027082F03LogY ^ 2) = N3.frac (9380138513352946505721) (5271039126225382716889081) := hBridge9.trans hBridge8
  have hInt11 : (27783853470198846114143851275438715637838457024561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146449778718730993248466839289572120459402124301756606525135890097529718441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87986998529687225391809225101646663885729841 : Int) * (9380138513352946505721 : Int) * (146449778718730993248466839289572120459402124301756606525135890097529718441 : Int) = (825330233582648220421753098009733022766379623739131744416766920361 : Int) * 27783853470198846114143851275438715637838457024561 * 5271039126225382716889081 := rfl
  have hBridge15 : (q11EdgeS001G027082F03LogP2 * (q11EdgeS001G027082F03LogY ^ 2)) = N3.frac (825330233582648220421753098009733022766379623739131744416766920361) (146449778718730993248466839289572120459402124301756606525135890097529718441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146449778718730993248466839289572120459402124301756606525135890097529718441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146449778718730993248466839289572120459402124301756606525135890097529718441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (825330233582648220421753098009733022766379623739131744416766920361 : Int) * 146449778718730993248466839289572120459402124301756606525135890097529718441 = (825330233582648220421753098009733022766379623739131744416766920361 : Int) * 146449778718730993248466839289572120459402124301756606525135890097529718441 := rfl
  have hBridge19 : (q11EdgeS001G027082F03LogP2 * (q11EdgeS001G027082F03LogY ^ 2)) = q11EdgeS001G027082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F03LogY ^ 2) 2 q11EdgeS001G027082F03LogP2 q11EdgeS001G027082F03LogP3 q11EdgeS001G027082F03LogP2_exact hBridge19
theorem q11EdgeS001G027082F03LogP4_exact : (q11EdgeS001G027082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G027082F03LogP4 := by
  have hBridge1 : q11EdgeS001G027082F03LogP4 = N3.frac (7741711910263181962917891754073577124538365020247375370101089402264985098858517237885281) (771942513653480463496942856453633880023653112691505792464443386796823616515507817702749685357242721) := rfl
  have hBridge2 : q11EdgeS001G027082F03LogP3 = N3.frac (825330233582648220421753098009733022766379623739131744416766920361) (146449778718730993248466839289572120459402124301756606525135890097529718441) := rfl
  have hBridge3 : q11EdgeS001G027082F03LogY = N3.frac (96851115189) (2295874370741) := rfl
  have hInt4 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96851115189 : Int) * (96851115189 : Int) * (5271039126225382716889081 : Int) = (9380138513352946505721 : Int) * 2295874370741 * 2295874370741 := rfl
  have hBridge8 : (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) = N3.frac (9380138513352946505721) (5271039126225382716889081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F03LogY ^ 2) = (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) := pow_two q11EdgeS001G027082F03LogY
  have hBridge10 : (q11EdgeS001G027082F03LogY ^ 2) = N3.frac (9380138513352946505721) (5271039126225382716889081) := hBridge9.trans hBridge8
  have hInt11 : (146449778718730993248466839289572120459402124301756606525135890097529718441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (771942513653480463496942856453633880023653112691505792464443386796823616515507817702749685357242721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (825330233582648220421753098009733022766379623739131744416766920361 : Int) * (9380138513352946505721 : Int) * (771942513653480463496942856453633880023653112691505792464443386796823616515507817702749685357242721 : Int) = (7741711910263181962917891754073577124538365020247375370101089402264985098858517237885281 : Int) * 146449778718730993248466839289572120459402124301756606525135890097529718441 * 5271039126225382716889081 := rfl
  have hBridge15 : (q11EdgeS001G027082F03LogP3 * (q11EdgeS001G027082F03LogY ^ 2)) = N3.frac (7741711910263181962917891754073577124538365020247375370101089402264985098858517237885281) (771942513653480463496942856453633880023653112691505792464443386796823616515507817702749685357242721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (771942513653480463496942856453633880023653112691505792464443386796823616515507817702749685357242721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (771942513653480463496942856453633880023653112691505792464443386796823616515507817702749685357242721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7741711910263181962917891754073577124538365020247375370101089402264985098858517237885281 : Int) * 771942513653480463496942856453633880023653112691505792464443386796823616515507817702749685357242721 = (7741711910263181962917891754073577124538365020247375370101089402264985098858517237885281 : Int) * 771942513653480463496942856453633880023653112691505792464443386796823616515507817702749685357242721 := rfl
  have hBridge19 : (q11EdgeS001G027082F03LogP3 * (q11EdgeS001G027082F03LogY ^ 2)) = q11EdgeS001G027082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F03LogY ^ 2) 3 q11EdgeS001G027082F03LogP3 q11EdgeS001G027082F03LogP4 q11EdgeS001G027082F03LogP3_exact hBridge19
theorem q11EdgeS001G027082F03LogP5_exact : (q11EdgeS001G027082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G027082F03LogP5 := by
  have hBridge1 : q11EdgeS001G027082F03LogP5 = N3.frac (72618330048742883263319092290441349113390503586115245275355583957340554800238740914714354388798007448408192601) (4068939192664267230178408509450735689134508946156616546401292234338254340588647930509983375170518480694641033737312951629401) := rfl
  have hBridge2 : q11EdgeS001G027082F03LogP4 = N3.frac (7741711910263181962917891754073577124538365020247375370101089402264985098858517237885281) (771942513653480463496942856453633880023653112691505792464443386796823616515507817702749685357242721) := rfl
  have hBridge3 : q11EdgeS001G027082F03LogY = N3.frac (96851115189) (2295874370741) := rfl
  have hInt4 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96851115189 : Int) * (96851115189 : Int) * (5271039126225382716889081 : Int) = (9380138513352946505721 : Int) * 2295874370741 * 2295874370741 := rfl
  have hBridge8 : (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) = N3.frac (9380138513352946505721) (5271039126225382716889081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F03LogY ^ 2) = (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) := pow_two q11EdgeS001G027082F03LogY
  have hBridge10 : (q11EdgeS001G027082F03LogY ^ 2) = N3.frac (9380138513352946505721) (5271039126225382716889081) := hBridge9.trans hBridge8
  have hInt11 : (771942513653480463496942856453633880023653112691505792464443386796823616515507817702749685357242721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4068939192664267230178408509450735689134508946156616546401292234338254340588647930509983375170518480694641033737312951629401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7741711910263181962917891754073577124538365020247375370101089402264985098858517237885281 : Int) * (9380138513352946505721 : Int) * (4068939192664267230178408509450735689134508946156616546401292234338254340588647930509983375170518480694641033737312951629401 : Int) = (72618330048742883263319092290441349113390503586115245275355583957340554800238740914714354388798007448408192601 : Int) * 771942513653480463496942856453633880023653112691505792464443386796823616515507817702749685357242721 * 5271039126225382716889081 := rfl
  have hBridge15 : (q11EdgeS001G027082F03LogP4 * (q11EdgeS001G027082F03LogY ^ 2)) = N3.frac (72618330048742883263319092290441349113390503586115245275355583957340554800238740914714354388798007448408192601) (4068939192664267230178408509450735689134508946156616546401292234338254340588647930509983375170518480694641033737312951629401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4068939192664267230178408509450735689134508946156616546401292234338254340588647930509983375170518480694641033737312951629401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4068939192664267230178408509450735689134508946156616546401292234338254340588647930509983375170518480694641033737312951629401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72618330048742883263319092290441349113390503586115245275355583957340554800238740914714354388798007448408192601 : Int) * 4068939192664267230178408509450735689134508946156616546401292234338254340588647930509983375170518480694641033737312951629401 = (72618330048742883263319092290441349113390503586115245275355583957340554800238740914714354388798007448408192601 : Int) * 4068939192664267230178408509450735689134508946156616546401292234338254340588647930509983375170518480694641033737312951629401 := rfl
  have hBridge19 : (q11EdgeS001G027082F03LogP4 * (q11EdgeS001G027082F03LogY ^ 2)) = q11EdgeS001G027082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F03LogY ^ 2) 4 q11EdgeS001G027082F03LogP4 q11EdgeS001G027082F03LogP5 q11EdgeS001G027082F03LogP4_exact hBridge19
theorem q11EdgeS001G027082F03LogP6_exact : (q11EdgeS001G027082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G027082F03LogP6 := by
  have hBridge1 : q11EdgeS001G027082F03LogP6 = N3.frac (681169994465588672374920634058325367742729451315048463915468098280598694972015229193488740778715832098841265355564745075192116370321) (21447537686765273322489175564566714834604337825794789992702680211113233413157964640135399520864354842364053494841594078308353491439940959180735470481) := rfl
  have hBridge2 : q11EdgeS001G027082F03LogP5 = N3.frac (72618330048742883263319092290441349113390503586115245275355583957340554800238740914714354388798007448408192601) (4068939192664267230178408509450735689134508946156616546401292234338254340588647930509983375170518480694641033737312951629401) := rfl
  have hBridge3 : q11EdgeS001G027082F03LogY = N3.frac (96851115189) (2295874370741) := rfl
  have hInt4 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (96851115189 : Int) * (96851115189 : Int) * (5271039126225382716889081 : Int) = (9380138513352946505721 : Int) * 2295874370741 * 2295874370741 := rfl
  have hBridge8 : (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) = N3.frac (9380138513352946505721) (5271039126225382716889081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F03LogY ^ 2) = (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) := pow_two q11EdgeS001G027082F03LogY
  have hBridge10 : (q11EdgeS001G027082F03LogY ^ 2) = N3.frac (9380138513352946505721) (5271039126225382716889081) := hBridge9.trans hBridge8
  have hInt11 : (4068939192664267230178408509450735689134508946156616546401292234338254340588647930509983375170518480694641033737312951629401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21447537686765273322489175564566714834604337825794789992702680211113233413157964640135399520864354842364053494841594078308353491439940959180735470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72618330048742883263319092290441349113390503586115245275355583957340554800238740914714354388798007448408192601 : Int) * (9380138513352946505721 : Int) * (21447537686765273322489175564566714834604337825794789992702680211113233413157964640135399520864354842364053494841594078308353491439940959180735470481 : Int) = (681169994465588672374920634058325367742729451315048463915468098280598694972015229193488740778715832098841265355564745075192116370321 : Int) * 4068939192664267230178408509450735689134508946156616546401292234338254340588647930509983375170518480694641033737312951629401 * 5271039126225382716889081 := rfl
  have hBridge15 : (q11EdgeS001G027082F03LogP5 * (q11EdgeS001G027082F03LogY ^ 2)) = N3.frac (681169994465588672374920634058325367742729451315048463915468098280598694972015229193488740778715832098841265355564745075192116370321) (21447537686765273322489175564566714834604337825794789992702680211113233413157964640135399520864354842364053494841594078308353491439940959180735470481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21447537686765273322489175564566714834604337825794789992702680211113233413157964640135399520864354842364053494841594078308353491439940959180735470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21447537686765273322489175564566714834604337825794789992702680211113233413157964640135399520864354842364053494841594078308353491439940959180735470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (681169994465588672374920634058325367742729451315048463915468098280598694972015229193488740778715832098841265355564745075192116370321 : Int) * 21447537686765273322489175564566714834604337825794789992702680211113233413157964640135399520864354842364053494841594078308353491439940959180735470481 = (681169994465588672374920634058325367742729451315048463915468098280598694972015229193488740778715832098841265355564745075192116370321 : Int) * 21447537686765273322489175564566714834604337825794789992702680211113233413157964640135399520864354842364053494841594078308353491439940959180735470481 := rfl
  have hBridge19 : (q11EdgeS001G027082F03LogP5 * (q11EdgeS001G027082F03LogY ^ 2)) = q11EdgeS001G027082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F03LogY ^ 2) 5 q11EdgeS001G027082F03LogP5 q11EdgeS001G027082F03LogP6 q11EdgeS001G027082F03LogP5_exact hBridge19
def q11EdgeS001G027082F03LogPositive : QI := ⟨((3903437475497 : Rat) / 1099511627776), ((3903437475499 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G027082F03LogPositive_exact : logPos q11EdgeS001G027082F03LogArgument q11EdgeS001G027082F03LogK = q11EdgeS001G027082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G027082F03LogArgument q11EdgeS001G027082F03LogK q11EdgeS001G027082F03LogDown q11EdgeS001G027082F03LogUp q11EdgeS001G027082F03LogY q11EdgeS001G027082F03LogH0 q11EdgeS001G027082F03LogP6 q11EdgeS001G027082F03LogPositive
    q11EdgeS001G027082F03LogDown_exact q11EdgeS001G027082F03LogUp_exact q11EdgeS001G027082F03LogY_exact q11EdgeS001G027082F03LogH0_exact q11EdgeS001G027082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F03LogDown = N3.frac (1196362742965) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G027082F03LogUp = N3.frac (598181371483) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G027082F03LogY = N3.frac (96851115189) (2295874370741) := rfl
  have hBridge7 : q11EdgeS001G027082F03LogH0 = N3.frac (223924547860607497433057036802962981954529627427302451754028481369537531069489509900207166254907551003131499210645583485140596) (223791655596534697659812468019790462902397992038613910052071072888603988732375636178049085634378516438205256855552212339617055) := rfl
  have hBridge8 : q11EdgeS001G027082F03LogP6 = N3.frac (681169994465588672374920634058325367742729451315048463915468098280598694972015229193488740778715832098841265355564745075192116370321) (21447537686765273322489175564566714834604337825794789992702680211113233413157964640135399520864354842364053494841594078308353491439940959180735470481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1196362742965 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196362742964 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G027082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2295874370741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2295874370740 rfl
  have hInt15 : (0 : Int) * 2295874370741 ≤ (96851115189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96851115189 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G027082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (223791655596534697659812468019790462902397992038613910052071072888603988732375636178049085634378516438205256855552212339617055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (513797526469780689969894635299002615350716094471594638514648249011932427820885567964317998717839199224173618694639211837288721533036587755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96851115189 : Int) * (223924547860607497433057036802962981954529627427302451754028481369537531069489509900207166254907551003131499210645583485140596 : Int) * (513797526469780689969894635299002615350716094471594638514648249011932427820885567964317998717839199224173618694639211837288721533036587755 : Int) = (21687342178492440249406028887810780061781077306274923478371527543907819897269794886772120153917324958750181329764497981173467933056112644 : Int) * 2295874370741 * 223791655596534697659812468019790462902397992038613910052071072888603988732375636178049085634378516438205256855552212339617055 := rfl
  have hBridge21 : (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogH0) = N3.frac (21687342178492440249406028887810780061781077306274923478371527543907819897269794886772120153917324958750181329764497981173467933056112644) (513797526469780689969894635299002615350716094471594638514648249011932427820885567964317998717839199224173618694639211837288721533036587755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (513797526469780689969894635299002615350716094471594638514648249011932427820885567964317998717839199224173618694639211837288721533036587755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (513797526469780689969894635299002615350716094471594638514648249011932427820885567964317998717839199224173618694639211837288721533036587755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (21687342178492440249406028887810780061781077306274923478371527543907819897269794886772120153917324958750181329764497981173467933056112644 : Int) * (513797526469780689969894635299002615350716094471594638514648249011932427820885567964317998717839199224173618694639211837288721533036587755 : Int) = (43374684356984880498812057775621560123562154612549846956743055087815639794539589773544240307834649917500362659528995962346935866112225288 : Int) * 1 * 513797526469780689969894635299002615350716094471594638514648249011932427820885567964317998717839199224173618694639211837288721533036587755 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogH0)) = N3.frac (43374684356984880498812057775621560123562154612549846956743055087815639794539589773544240307834649917500362659528995962346935866112225288) (513797526469780689969894635299002615350716094471594638514648249011932427820885567964317998717839199224173618694639211837288721533036587755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21447537686765273322489175564566714834604337825794789992702680211113233413157964640135399520864354842364053494841594078308353491439940959180735470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49240852090546104653040710313083479837210823997505597552692509911593747797531897737803188888003083574129507566307506694009542949923464779653263015180144455596421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96851115189 : Int) * (681169994465588672374920634058325367742729451315048463915468098280598694972015229193488740778715832098841265355564745075192116370321 : Int) * (49240852090546104653040710313083479837210823997505597552692509911593747797531897737803188888003083574129507566307506694009542949923464779653263015180144455596421 : Int) = (65972073597277221004877020523915786735691875006576526307794510745429037050617722094080813601933968614102859024378316167424852128886651751905669 : Int) * 2295874370741 * 21447537686765273322489175564566714834604337825794789992702680211113233413157964640135399520864354842364053494841594078308353491439940959180735470481 := rfl
  have hBridge31 : (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogP6) = N3.frac (65972073597277221004877020523915786735691875006576526307794510745429037050617722094080813601933968614102859024378316167424852128886651751905669) (49240852090546104653040710313083479837210823997505597552692509911593747797531897737803188888003083574129507566307506694009542949923464779653263015180144455596421) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2295874370741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (96851115189 : Int) * (96851115189 : Int) * (5271039126225382716889081 : Int) = (9380138513352946505721 : Int) * 2295874370741 * 2295874370741 := rfl
  have hBridge36 : (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) = N3.frac (9380138513352946505721) (5271039126225382716889081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G027082F03LogY ^ 2) = (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogY) := pow_two q11EdgeS001G027082F03LogY
  have hBridge38 : (q11EdgeS001G027082F03LogY ^ 2) = N3.frac (9380138513352946505721) (5271039126225382716889081) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5271039126225382716889081 - (9380138513352946505721 : Int) * 1) * (5271039126225382716889081 : Int) = (5261658987712029770383360 : Int) * 1 * 5271039126225382716889081 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G027082F03LogY ^ 2)) = N3.frac (5261658987712029770383360) (5271039126225382716889081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49240852090546104653040710313083479837210823997505597552692509911593747797531897737803188888003083574129507566307506694009542949923464779653263015180144455596421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5271039126225382716889081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49153224963889656110817693520749910047266200294323662521170429355070850619569743664656622926598918254317833388400054059273778910332822425956636317321497684213760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5261658987712029770383360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (65972073597277221004877020523915786735691875006576526307794510745429037050617722094080813601933968614102859024378316167424852128886651751905669 : Int) * 5271039126225382716889081 * (49153224963889656110817693520749910047266200294323662521170429355070850619569743664656622926598918254317833388400054059273778910332822425956636317321497684213760 : Int) = (65972073597277221004877020523915786735691875006576526307794510745429037050617722094080813601933968614102859024378316167424852128886651751905669 : Int) * 49240852090546104653040710313083479837210823997505597552692509911593747797531897737803188888003083574129507566307506694009542949923464779653263015180144455596421 * (5261658987712029770383360 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogP6) / ((1 : Rat) - (q11EdgeS001G027082F03LogY ^ 2))) = N3.frac (65972073597277221004877020523915786735691875006576526307794510745429037050617722094080813601933968614102859024378316167424852128886651751905669) (49153224963889656110817693520749910047266200294323662521170429355070850619569743664656622926598918254317833388400054059273778910332822425956636317321497684213760) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49153224963889656110817693520749910047266200294323662521170429355070850619569743664656622926598918254317833388400054059273778910332822425956636317321497684213760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24576612481944828055408846760374955023633100147161831260585214677535425309784871832328311463299459127158916694200027029636889455166411212978318158660748842106880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (65972073597277221004877020523915786735691875006576526307794510745429037050617722094080813601933968614102859024378316167424852128886651751905669 : Int) * (24576612481944828055408846760374955023633100147161831260585214677535425309784871832328311463299459127158916694200027029636889455166411212978318158660748842106880 : Int) = (65972073597277221004877020523915786735691875006576526307794510745429037050617722094080813601933968614102859024378316167424852128886651751905669 : Int) * 1 * 49153224963889656110817693520749910047266200294323662521170429355070850619569743664656622926598918254317833388400054059273778910332822425956636317321497684213760 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogP6) / ((1 : Rat) - (q11EdgeS001G027082F03LogY ^ 2)))) = N3.frac (65972073597277221004877020523915786735691875006576526307794510745429037050617722094080813601933968614102859024378316167424852128886651751905669) (24576612481944828055408846760374955023633100147161831260585214677535425309784871832328311463299459127158916694200027029636889455166411212978318158660748842106880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G027082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G027082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G027082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G027082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((598181371483 : Int) * 1099511627776 - (1196362742965 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G027082F03LogUp - q11EdgeS001G027082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1196362742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1196362742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1196362742965 : Int) = (1 : Int) * 1099511627776 * (1196362742965 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G027082F03LogUp - q11EdgeS001G027082F03LogDown) / q11EdgeS001G027082F03LogDown) = N3.frac (1) (1196362742965) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (513797526469780689969894635299002615350716094471594638514648249011932427820885567964317998717839199224173618694639211837288721533036587755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24576612481944828055408846760374955023633100147161831260585214677535425309784871832328311463299459127158916694200027029636889455166411212978318158660748842106880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (270342737301393108609497314364124505259964101618780143866437361452889678407633590155611426096294050398748083636200297326005784006830523342761499745268237263175680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((43374684356984880498812057775621560123562154612549846956743055087815639794539589773544240307834649917500362659528995962346935866112225288 : Int) * 24576612481944828055408846760374955023633100147161831260585214677535425309784871832328311463299459127158916694200027029636889455166411212978318158660748842106880 - (65972073597277221004877020523915786735691875006576526307794510745429037050617722094080813601933968614102859024378316167424852128886651751905669 : Int) * 513797526469780689969894635299002615350716094471594638514648249011932427820885567964317998717839199224173618694639211837288721533036587755) * (270342737301393108609497314364124505259964101618780143866437361452889678407633590155611426096294050398748083636200297326005784006830523342761499745268237263175680 : Int) = (22822279778610187198592207226870845935785650517015327811776253956363540825930960146584214632384215654632325049373320883280893436278509381751808897810391373678409 : Int) * 513797526469780689969894635299002615350716094471594638514648249011932427820885567964317998717839199224173618694639211837288721533036587755 * 24576612481944828055408846760374955023633100147161831260585214677535425309784871832328311463299459127158916694200027029636889455166411212978318158660748842106880 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogP6) / ((1 : Rat) - (q11EdgeS001G027082F03LogY ^ 2))))) = N3.frac (22822279778610187198592207226870845935785650517015327811776253956363540825930960146584214632384215654632325049373320883280893436278509381751808897810391373678409) (270342737301393108609497314364124505259964101618780143866437361452889678407633590155611426096294050398748083636200297326005784006830523342761499745268237263175680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G027082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (270342737301393108609497314364124505259964101618780143866437361452889678407633590155611426096294050398748083636200297326005784006830523342761499745268237263175680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5156378503826009914579340255053033929061204941154101254776713589723390167381927302467564126897698410010301277851110407371631317268953768592100138573994393600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((22822279778610187198592207226870845935785650517015327811776253956363540825930960146584214632384215654632325049373320883280893436278509381751808897810391373678409 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 270342737301393108609497314364124505259964101618780143866437361452889678407633590155611426096294050398748083636200297326005784006830523342761499745268237263175680) * (5156378503826009914579340255053033929061204941154101254776713589723390167381927302467564126897698410010301277851110407371631317268953768592100138573994393600000000000000000000 : Int) = (18305946550468504756039861478799536084503805994395885489140594746052926510308426395767467364821231630316407699609206591076526497237881309103589646836100044190980151421878375781 : Int) * 270342737301393108609497314364124505259964101618780143866437361452889678407633590155611426096294050398748083636200297326005784006830523342761499745268237263175680 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogP6) / ((1 : Rat) - (q11EdgeS001G027082F03LogY ^ 2))))) + ((q11EdgeS001G027082F03LogK : Rat) * L2.lo)) = N3.frac (18305946550468504756039861478799536084503805994395885489140594746052926510308426395767467364821231630316407699609206591076526497237881309103589646836100044190980151421878375781) (5156378503826009914579340255053033929061204941154101254776713589723390167381927302467564126897698410010301277851110407371631317268953768592100138573994393600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (513797526469780689969894635299002615350716094471594638514648249011932427820885567964317998717839199224173618694639211837288721533036587755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24576612481944828055408846760374955023633100147161831260585214677535425309784871832328311463299459127158916694200027029636889455166411212978318158660748842106880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (270342737301393108609497314364124505259964101618780143866437361452889678407633590155611426096294050398748083636200297326005784006830523342761499745268237263175680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((43374684356984880498812057775621560123562154612549846956743055087815639794539589773544240307834649917500362659528995962346935866112225288 : Int) * 24576612481944828055408846760374955023633100147161831260585214677535425309784871832328311463299459127158916694200027029636889455166411212978318158660748842106880 + (65972073597277221004877020523915786735691875006576526307794510745429037050617722094080813601933968614102859024378316167424852128886651751905669 : Int) * 513797526469780689969894635299002615350716094471594638514648249011932427820885567964317998717839199224173618694639211837288721533036587755) * (270342737301393108609497314364124505259964101618780143866437361452889678407633590155611426096294050398748083636200297326005784006830523342761499745268237263175680 : Int) = (22822279778610188649977826366969708043080102043162635996997504101047119597410196546023029745974101724410224291920630393543791972601465065098555733316729915603127 : Int) * 513797526469780689969894635299002615350716094471594638514648249011932427820885567964317998717839199224173618694639211837288721533036587755 * 24576612481944828055408846760374955023633100147161831260585214677535425309784871832328311463299459127158916694200027029636889455166411212978318158660748842106880 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogP6) / ((1 : Rat) - (q11EdgeS001G027082F03LogY ^ 2))))) = N3.frac (22822279778610188649977826366969708043080102043162635996997504101047119597410196546023029745974101724410224291920630393543791972601465065098555733316729915603127) (270342737301393108609497314364124505259964101618780143866437361452889678407633590155611426096294050398748083636200297326005784006830523342761499745268237263175680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (270342737301393108609497314364124505259964101618780143866437361452889678407633590155611426096294050398748083636200297326005784006830523342761499745268237263175680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1196362742965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (270342737301393108609497314364124505259964101618780143866437361452889678407633590155611426096294050398748083636200297326005784006830523342761499745268237263175680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((22822279778610188649977826366969708043080102043162635996997504101047119597410196546023029745974101724410224291920630393543791972601465065098555733316729915603127 : Int) * 1196362742965 + (1 : Int) * 270342737301393108609497314364124505259964101618780143866437361452889678407633590155611426096294050398748083636200297326005784006830523342761499745268237263175680) * (270342737301393108609497314364124505259964101618780143866437361452889678407633590155611426096294050398748083636200297326005784006830523342761499745268237263175680 : Int) = (22822279778836159191848254772290720541837228536792054820261385867282189677046667748967294353735011148992602715467986990271543614238367069045465749621795803396279 : Int) * 270342737301393108609497314364124505259964101618780143866437361452889678407633590155611426096294050398748083636200297326005784006830523342761499745268237263175680 * 1196362742965 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogP6) / ((1 : Rat) - (q11EdgeS001G027082F03LogY ^ 2))))) + ((q11EdgeS001G027082F03LogUp - q11EdgeS001G027082F03LogDown) / q11EdgeS001G027082F03LogDown)) = N3.frac (22822279778836159191848254772290720541837228536792054820261385867282189677046667748967294353735011148992602715467986990271543614238367069045465749621795803396279) (270342737301393108609497314364124505259964101618780143866437361452889678407633590155611426096294050398748083636200297326005784006830523342761499745268237263175680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G027082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (270342737301393108609497314364124505259964101618780143866437361452889678407633590155611426096294050398748083636200297326005784006830523342761499745268237263175680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5156378503826009914579340255053033929061204941154101254776713589723390167381927302467564126897698410010301277851110407371631317268953768592100138573994393600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((22822279778836159191848254772290720541837228536792054820261385867282189677046667748967294353735011148992602715467986990271543614238367069045465749621795803396279 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 270342737301393108609497314364124505259964101618780143866437361452889678407633590155611426096294050398748083636200297326005784006830523342761499745268237263175680) * (5156378503826009914579340255053033929061204941154101254776713589723390167381927302467564126897698410010301277851110407371631317268953768592100138573994393600000000000000000000 : Int) = (18305946550472814829789551748878707077337879339419943822247302365128941020853163151322573110392157599347519126851030480980250988283658804944114048917504864565119508010744441499 : Int) * 270342737301393108609497314364124505259964101618780143866437361452889678407633590155611426096294050398748083636200297326005784006830523342761499745268237263175680 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogP6) / ((1 : Rat) - (q11EdgeS001G027082F03LogY ^ 2))))) + ((q11EdgeS001G027082F03LogUp - q11EdgeS001G027082F03LogDown) / q11EdgeS001G027082F03LogDown)) + ((q11EdgeS001G027082F03LogK : Rat) * L2.hi)) = N3.frac (18305946550472814829789551748878707077337879339419943822247302365128941020853163151322573110392157599347519126851030480980250988283658804944114048917504864565119508010744441499) (5156378503826009914579340255053033929061204941154101254776713589723390167381927302467564126897698410010301277851110407371631317268953768592100138573994393600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5156378503826009914579340255053033929061204941154101254776713589723390167381927302467564126897698410010301277851110407371631317268953768592100138573994393600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3903437475497 : Int) * 5156378503826009914579340255053033929061204941154101254776713589723390167381927302467564126897698410010301277851110407371631317268953768592100138573994393600000000000000000000 ≤ (18305946550468504756039861478799536084503805994395885489140594746052926510308426395767467364821231630316407699609206591076526497237881309103589646836100044190980151421878375781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4479703042113322200433576761072419466018944328338393461323860900058566853005184855038793144050445938646808441475836987068887014421967144804782578594745687576453854462325293056 rfl
  have hInt114 : (18305946550468504756039861478799536084503805994395885489140594746052926510308426395767467364821231630316407699609206591076526497237881309103589646836100044190980151421878375781 : Int) * 1099511627776 < ((3903437475497 : Int)+1) * 5156378503826009914579340255053033929061204941154101254776713589723390167381927302467564126897698410010301277851110407371631317268953768592100138573994393600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 676675461712687714145763493980614463042260612815707793452852689664823314376742447428770982847252471363492836375273420302744302846986623787317559979248706023546145537674706943 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogP6) / ((1 : Rat) - (q11EdgeS001G027082F03LogY ^ 2))))) + ((q11EdgeS001G027082F03LogK : Rat) * L2.lo))) = N3.frac (3903437475497) 1099511627776 := root129_rdn_cert (3903437475497 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5156378503826009914579340255053033929061204941154101254776713589723390167381927302467564126897698410010301277851110407371631317268953768592100138573994393600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3903437475499 : Int)-1) * 5156378503826009914579340255053033929061204941154101254776713589723390167381927302467564126897698410010301277851110407371631317268953768592100138573994393600000000000000000000 < (18305946550472814829789551748878707077337879339419943822247302365128941020853163151322573110392157599347519126851030480980250988283658804944114048917504864565119508010744441499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4062300742643869116432603229653400600933387102917617560917210877974603255434586333070143686140238481728882338793053654477206680277068014187218950403604592065892570109495476223 rfl
  have hInt118 : (18305946550472814829789551748878707077337879339419943822247302365128941020853163151322573110392157599347519126851030480980250988283658804944114048917504864565119508010744441499 : Int) * 1099511627776 ≤ (3903437475499 : Int) * 5156378503826009914579340255053033929061204941154101254776713589723390167381927302467564126897698410010301277851110407371631317268953768592100138573994393600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1094077761182140798146737025399633328127817838236483693859502711748786911947340969397420440757459928281418939058056752894424636991885754404881188170389801534107429890504523776 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogP6) / ((1 : Rat) - (q11EdgeS001G027082F03LogY ^ 2))))) + ((q11EdgeS001G027082F03LogUp - q11EdgeS001G027082F03LogDown) / q11EdgeS001G027082F03LogDown)) + ((q11EdgeS001G027082F03LogK : Rat) * L2.hi))) = N3.frac (3903437475499) 1099511627776 := root129_rup_cert (3903437475499 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G027082F03LogPositive.lo = N3.frac (3903437475497) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G027082F03LogPositive.hi = N3.frac (3903437475499) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3903437475497 : Int) * 1099511627776 = (3903437475497 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogP6) / ((1 : Rat) - (q11EdgeS001G027082F03LogY ^ 2))))) + ((q11EdgeS001G027082F03LogK : Rat) * L2.lo))) = q11EdgeS001G027082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3903437475499 : Int) * 1099511627776 = (3903437475499 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G027082F03LogY * q11EdgeS001G027082F03LogP6) / ((1 : Rat) - (q11EdgeS001G027082F03LogY ^ 2))))) + ((q11EdgeS001G027082F03LogUp - q11EdgeS001G027082F03LogDown) / q11EdgeS001G027082F03LogDown)) + ((q11EdgeS001G027082F03LogK : Rat) * L2.hi))) = q11EdgeS001G027082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G027082F03LogValue : QI := ⟨((3903437475497 : Rat) / 1099511627776), ((3903437475499 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G027082F03LogValue_exact : logI q11EdgeS001G027082F03LogArgument = q11EdgeS001G027082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G027082F03LogArgument q11EdgeS001G027082F03LogK q11EdgeS001G027082F03LogPositive q11EdgeS001G027082F03LogValue q11EdgeS001G027082F03LogK_exact q11EdgeS001G027082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F03LogArgument = N3.frac (3418552201818682767792020928690715004044441) (98181391841682553141533422393886025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98181391841682553141533422393886025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98181391841682553141533422393886024999999 rfl
  have hInt7 : (0 : Int) * 98181391841682553141533422393886025000000 < (3418552201818682767792020928690715004044441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3418552201818682767792020928690715004044440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G027082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082F03LogPositive.lo = N3.frac (3903437475497) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G027082F03LogPositive.hi = N3.frac (3903437475499) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G027082F03LogValue.lo = N3.frac (3903437475497) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G027082F03LogValue.hi = N3.frac (3903437475499) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3903437475497 : Int) * 1099511627776 = (3903437475497 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G027082F03LogPositive.lo = q11EdgeS001G027082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3903437475499 : Int) * 1099511627776 = (3903437475499 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G027082F03LogPositive.hi = q11EdgeS001G027082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G027082F03AtanMagnitude : Rat := ((1848560818531686524229 : Rat) / 37082367887500000000)
def q11EdgeS001G027082F03AtanReduced : Rat := ((37082367887500000000 : Rat) / 1848560818531686524229)
def q11EdgeS001G027082F03AtanRatio : Rat := ((37082367887500000000 : Rat) / 1848560818531686524229)
def q11EdgeS001G027082F03AtanDown : Rat := ((22056344735 : Rat) / 1099511627776)
def q11EdgeS001G027082F03AtanUp : Rat := ((689260773 : Rat) / 34359738368)
def q11EdgeS001G027082F03AtanIndex : Nat := 0
theorem q11EdgeS001G027082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G027082F03AtanArgument = q11EdgeS001G027082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G027082F03AtanArgument = N3.frac (1848560818531686524229) (37082367887500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt5 : (0 : Int) * 37082367887500000000 ≤ (1848560818531686524229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1848560818531686524229 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G027082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G027082F03AtanMagnitude = N3.frac (1848560818531686524229) (37082367887500000000) := rfl
  have hInt8 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1848560818531686524229 : Int) * 37082367887500000000 = (1848560818531686524229 : Int) * 37082367887500000000 := rfl
  have hBridge11 : q11EdgeS001G027082F03AtanArgument = q11EdgeS001G027082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G027082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G027082F03AtanMagnitude = q11EdgeS001G027082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G027082F03AtanMagnitude = N3.frac (1848560818531686524229) (37082367887500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt5 : (1 : Int) * 37082367887500000000 < (1848560818531686524229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1811478450644186524228 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G027082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1848560818531686524229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1848560818531686524229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 37082367887500000000 * (1848560818531686524229 : Int) = (37082367887500000000 : Int) * 1 * (1848560818531686524229 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G027082F03AtanMagnitude) = N3.frac (37082367887500000000) (1848560818531686524229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G027082F03AtanReduced = N3.frac (37082367887500000000) (1848560818531686524229) := rfl
  have hInt14 : (1848560818531686524229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1848560818531686524229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (37082367887500000000 : Int) * 1848560818531686524229 = (37082367887500000000 : Int) * 1848560818531686524229 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G027082F03AtanMagnitude) = q11EdgeS001G027082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G027082F03AtanIndex_exact : atIdx q11EdgeS001G027082F03AtanReduced = q11EdgeS001G027082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G027082F03AtanReduced = N3.frac (37082367887500000000) (1848560818531686524229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1848560818531686524229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1848560818531686524228 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (37082367887500000000 : Int) * 8 < (1 : Int) * 1848560818531686524229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1551901875431686524228 rfl
  have hBridge13 : q11EdgeS001G027082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G027082F03AtanIndex]
theorem q11EdgeS001G027082F03AtanRatio_exact : (q11EdgeS001G027082F03AtanReduced - (q11EdgeS001G027082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G027082F03AtanReduced * ((q11EdgeS001G027082F03AtanIndex : Rat) / 4)) = q11EdgeS001G027082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G027082F03AtanReduced = N3.frac (37082367887500000000) (1848560818531686524229) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G027082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G027082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G027082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G027082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1848560818531686524229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1848560818531686524229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((37082367887500000000 : Int) * 1 - (0 : Int) * 1848560818531686524229) * (1848560818531686524229 : Int) = (37082367887500000000 : Int) * 1848560818531686524229 * 1 := rfl
  have hBridge16 : (q11EdgeS001G027082F03AtanReduced - ((q11EdgeS001G027082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (37082367887500000000) (1848560818531686524229) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1848560818531686524229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37082367887500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1848560818531686524229 * 1 := rfl
  have hBridge22 : (q11EdgeS001G027082F03AtanReduced * ((q11EdgeS001G027082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G027082F03AtanReduced * ((q11EdgeS001G027082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1848560818531686524229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1848560818531686524229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (37082367887500000000 : Int) * 1 * (1848560818531686524229 : Int) = (37082367887500000000 : Int) * 1848560818531686524229 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082F03AtanReduced - ((q11EdgeS001G027082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082F03AtanReduced * ((q11EdgeS001G027082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (37082367887500000000) (1848560818531686524229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G027082F03AtanRatio = N3.frac (37082367887500000000) (1848560818531686524229) := rfl
  have hInt35 : (1848560818531686524229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1848560818531686524229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (37082367887500000000 : Int) * 1848560818531686524229 = (37082367887500000000 : Int) * 1848560818531686524229 := rfl
  have hBridge38 : ((q11EdgeS001G027082F03AtanReduced - ((q11EdgeS001G027082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082F03AtanReduced * ((q11EdgeS001G027082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G027082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G027082F03AtanDown_exact : rdn q11EdgeS001G027082F03AtanRatio = q11EdgeS001G027082F03AtanDown := by
  have hBridge1 : q11EdgeS001G027082F03AtanRatio = N3.frac (37082367887500000000) (1848560818531686524229) := rfl
  have hInt2 : 0 < (1848560818531686524229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (22056344735 : Int) * 1848560818531686524229 ≤ (37082367887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 624940943851245915685 rfl
  have hInt4 : (37082367887500000000 : Int) * 1099511627776 < ((22056344735 : Int)+1) * 1848560818531686524229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1223619874680440608543 rfl
  have hBridge5 : (rdn q11EdgeS001G027082F03AtanRatio) = N3.frac (22056344735) 1099511627776 := root129_rdn_cert (22056344735 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082F03AtanDown = N3.frac (22056344735) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22056344735 : Int) * 1099511627776 = (22056344735 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G027082F03AtanRatio) = q11EdgeS001G027082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G027082F03AtanUp_exact : rup q11EdgeS001G027082F03AtanRatio = q11EdgeS001G027082F03AtanUp := by
  have hBridge1 : q11EdgeS001G027082F03AtanRatio = N3.frac (37082367887500000000) (1848560818531686524229) := rfl
  have hInt2 : 0 < (1848560818531686524229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((22056344736 : Int)-1) * 1848560818531686524229 < (37082367887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 624940943851245915684 rfl
  have hInt4 : (37082367887500000000 : Int) * 1099511627776 ≤ (22056344736 : Int) * 1848560818531686524229 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1223619874680440608544 rfl
  have hBridge5 : (rup q11EdgeS001G027082F03AtanRatio) = N3.frac (22056344736) 1099511627776 := root129_rup_cert (22056344736 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082F03AtanUp = N3.frac (689260773) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22056344736 : Int) * 34359738368 = (689260773 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G027082F03AtanRatio) = q11EdgeS001G027082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G027082F03AtanH0 : Rat := ((1789259186738382781662808191586813727040984596472291775132688428473323544795677884460917157840560294451383407225647441118593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G027082F03AtanH1 : Rat := ((493293907299639993082927112544109309751698244580686795654308539626615804646602098515707300685591871 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G027082F03AtanH2 : Rat := ((1224073183610941728501934740804869536139312126872218907422112454912311205893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G027082F03AtanH3 : Rat := ((144643391683628940564388302331666344298473632004799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G027082F03AtanH4 : Rat := ((13293805674673298461785911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G027082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082F03AtanP1 : Rat := ((486482343069162220225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G027082F03AtanP2 : Rat := ((236665070118062046889063387056451399050625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G027082F03AtanP3 : Rat := ((115133377833662392889037891647894027995358731782523682173890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G027082F03AtanP4 : Rat := ((56010355413987225196625584379939730405411043884748003242361254388522905151312890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G027082F03AtanP5 : Rat := ((27248048937933040821745755497282969840167416213654197730719580806224858332203733435884623464287587890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G027082F03AtanP6 : Rat := ((13255694691388862837424422810240844212505069301102374594863732022037820961733351298077892722039250828577938310800449462890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G027082F03AtanH6_exact : hsum (-q11EdgeS001G027082F03AtanDown ^ 2) 6 0 = q11EdgeS001G027082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G027082F03AtanDown = N3.frac (22056344735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22056344735 : Int) * (22056344735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (486482343069162220225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanDown) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F03AtanDown ^ 2) = (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanDown) := pow_two q11EdgeS001G027082F03AtanDown
  have hBridge8 : (q11EdgeS001G027082F03AtanDown ^ 2) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F03AtanDown ^ 2)) = N3.frac (-486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G027082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G027082F03AtanH5_exact : hsum (-q11EdgeS001G027082F03AtanDown ^ 2) 5 1 = q11EdgeS001G027082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G027082F03AtanDown = N3.frac (22056344735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22056344735 : Int) * (22056344735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (486482343069162220225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanDown) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F03AtanDown ^ 2) = (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanDown) := pow_two q11EdgeS001G027082F03AtanDown
  have hBridge8 : (q11EdgeS001G027082F03AtanDown ^ 2) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F03AtanDown ^ 2)) = N3.frac (-486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-486482343069162220225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F03AtanDown ^ 2)) * q11EdgeS001G027082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082F03AtanDown ^ 2)) * q11EdgeS001G027082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082F03AtanDown ^ 2)) * q11EdgeS001G027082F03AtanH6)) = q11EdgeS001G027082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F03AtanDown ^ 2) 5 0 q11EdgeS001G027082F03AtanH6 q11EdgeS001G027082F03AtanH5 q11EdgeS001G027082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_25536c137fed7842 : q11EdgeS001G027082F03AtanH4 = N3.frac (13293805674673298461785911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G027082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F03AtanH4_exact : hsum (-q11EdgeS001G027082F03AtanDown ^ 2) 4 2 = q11EdgeS001G027082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G027082F03AtanDown = N3.frac (22056344735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22056344735 : Int) * (22056344735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (486482343069162220225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanDown) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F03AtanDown ^ 2) = (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanDown) := pow_two q11EdgeS001G027082F03AtanDown
  have hBridge8 : (q11EdgeS001G027082F03AtanDown ^ 2) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F03AtanDown ^ 2)) = N3.frac (-486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F03AtanH4 = N3.frac (13293805674673298461785911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_25536c137fed7842
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-486482343069162220225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-486482343069162220225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F03AtanDown ^ 2)) * q11EdgeS001G027082F03AtanH5) = N3.frac (-486482343069162220225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-486482343069162220225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293805674673298461785911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082F03AtanDown ^ 2)) * q11EdgeS001G027082F03AtanH5)) = N3.frac (13293805674673298461785911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293805674673298461785911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293805674673298461785911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082F03AtanDown ^ 2)) * q11EdgeS001G027082F03AtanH5)) = q11EdgeS001G027082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F03AtanDown ^ 2) 4 1 q11EdgeS001G027082F03AtanH5 q11EdgeS001G027082F03AtanH4 q11EdgeS001G027082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2377d27a52cb6dee : q11EdgeS001G027082F03AtanH3 = N3.frac (144643391683628940564388302331666344298473632004799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G027082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F03AtanH3_exact : hsum (-q11EdgeS001G027082F03AtanDown ^ 2) 3 3 = q11EdgeS001G027082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G027082F03AtanDown = N3.frac (22056344735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22056344735 : Int) * (22056344735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (486482343069162220225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanDown) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F03AtanDown ^ 2) = (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanDown) := pow_two q11EdgeS001G027082F03AtanDown
  have hBridge8 : (q11EdgeS001G027082F03AtanDown ^ 2) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F03AtanDown ^ 2)) = N3.frac (-486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F03AtanH3 = N3.frac (144643391683628940564388302331666344298473632004799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2377d27a52cb6dee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F03AtanH4 = N3.frac (13293805674673298461785911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_25536c137fed7842
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-486482343069162220225 : Int) * (13293805674673298461785911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-6467201732921191110928015320810663923384249975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F03AtanDown ^ 2)) * q11EdgeS001G027082F03AtanH4) = N3.frac (-6467201732921191110928015320810663923384249975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-6467201732921191110928015320810663923384249975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144643391683628940564388302331666344298473632004799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082F03AtanDown ^ 2)) * q11EdgeS001G027082F03AtanH4)) = N3.frac (144643391683628940564388302331666344298473632004799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144643391683628940564388302331666344298473632004799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144643391683628940564388302331666344298473632004799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082F03AtanDown ^ 2)) * q11EdgeS001G027082F03AtanH4)) = q11EdgeS001G027082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F03AtanDown ^ 2) 3 2 q11EdgeS001G027082F03AtanH4 q11EdgeS001G027082F03AtanH3 q11EdgeS001G027082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_de6d8bbb0f9d4656 : q11EdgeS001G027082F03AtanH2 = N3.frac (1224073183610941728501934740804869536139312126872218907422112454912311205893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G027082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F03AtanH2_exact : hsum (-q11EdgeS001G027082F03AtanDown ^ 2) 2 4 = q11EdgeS001G027082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G027082F03AtanDown = N3.frac (22056344735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22056344735 : Int) * (22056344735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (486482343069162220225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanDown) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F03AtanDown ^ 2) = (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanDown) := pow_two q11EdgeS001G027082F03AtanDown
  have hBridge8 : (q11EdgeS001G027082F03AtanDown ^ 2) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F03AtanDown ^ 2)) = N3.frac (-486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F03AtanH2 = N3.frac (1224073183610941728501934740804869536139312126872218907422112454912311205893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de6d8bbb0f9d4656
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F03AtanH3 = N3.frac (144643391683628940564388302331666344298473632004799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2377d27a52cb6dee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-486482343069162220225 : Int) * (144643391683628940564388302331666344298473632004799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-70366456095722379858085441994599065826842732517006111232128516694859775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F03AtanDown ^ 2)) * q11EdgeS001G027082F03AtanH3) = N3.frac (-70366456095722379858085441994599065826842732517006111232128516694859775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-70366456095722379858085441994599065826842732517006111232128516694859775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224073183610941728501934740804869536139312126872218907422112454912311205893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082F03AtanDown ^ 2)) * q11EdgeS001G027082F03AtanH3)) = N3.frac (1224073183610941728501934740804869536139312126872218907422112454912311205893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224073183610941728501934740804869536139312126872218907422112454912311205893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224073183610941728501934740804869536139312126872218907422112454912311205893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082F03AtanDown ^ 2)) * q11EdgeS001G027082F03AtanH3)) = q11EdgeS001G027082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F03AtanDown ^ 2) 2 3 q11EdgeS001G027082F03AtanH3 q11EdgeS001G027082F03AtanH2 q11EdgeS001G027082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_38edb69e2fa6212c : q11EdgeS001G027082F03AtanH1 = N3.frac (493293907299639993082927112544109309751698244580686795654308539626615804646602098515707300685591871) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G027082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F03AtanH1_exact : hsum (-q11EdgeS001G027082F03AtanDown ^ 2) 1 5 = q11EdgeS001G027082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G027082F03AtanDown = N3.frac (22056344735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22056344735 : Int) * (22056344735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (486482343069162220225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanDown) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F03AtanDown ^ 2) = (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanDown) := pow_two q11EdgeS001G027082F03AtanDown
  have hBridge8 : (q11EdgeS001G027082F03AtanDown ^ 2) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F03AtanDown ^ 2)) = N3.frac (-486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F03AtanH1 = N3.frac (493293907299639993082927112544109309751698244580686795654308539626615804646602098515707300685591871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_38edb69e2fa6212c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F03AtanH2 = N3.frac (1224073183610941728501934740804869536139312126872218907422112454912311205893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de6d8bbb0f9d4656
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-486482343069162220225 : Int) * (1224073183610941728501934740804869536139312126872218907422112454912311205893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-119097998090235950322901581057228721526500083699994203458071780316952008725868539596941396757185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F03AtanDown ^ 2)) * q11EdgeS001G027082F03AtanH2) = N3.frac (-119097998090235950322901581057228721526500083699994203458071780316952008725868539596941396757185) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-119097998090235950322901581057228721526500083699994203458071780316952008725868539596941396757185 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493293907299639993082927112544109309751698244580686795654308539626615804646602098515707300685591871 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082F03AtanDown ^ 2)) * q11EdgeS001G027082F03AtanH2)) = N3.frac (493293907299639993082927112544109309751698244580686795654308539626615804646602098515707300685591871) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493293907299639993082927112544109309751698244580686795654308539626615804646602098515707300685591871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493293907299639993082927112544109309751698244580686795654308539626615804646602098515707300685591871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082F03AtanDown ^ 2)) * q11EdgeS001G027082F03AtanH2)) = q11EdgeS001G027082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F03AtanDown ^ 2) 1 4 q11EdgeS001G027082F03AtanH2 q11EdgeS001G027082F03AtanH1 q11EdgeS001G027082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7df692bcbe9cfe65 : q11EdgeS001G027082F03AtanH0 = N3.frac (1789259186738382781662808191586813727040984596472291775132688428473323544795677884460917157840560294451383407225647441118593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G027082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F03AtanH0_exact : hsum (-q11EdgeS001G027082F03AtanDown ^ 2) 0 6 = q11EdgeS001G027082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G027082F03AtanDown = N3.frac (22056344735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22056344735 : Int) * (22056344735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (486482343069162220225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanDown) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F03AtanDown ^ 2) = (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanDown) := pow_two q11EdgeS001G027082F03AtanDown
  have hBridge8 : (q11EdgeS001G027082F03AtanDown ^ 2) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F03AtanDown ^ 2)) = N3.frac (-486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F03AtanH0 = N3.frac (1789259186738382781662808191586813727040984596472291775132688428473323544795677884460917157840560294451383407225647441118593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7df692bcbe9cfe65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F03AtanH1 = N3.frac (493293907299639993082927112544109309751698244580686795654308539626615804646602098515707300685591871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_38edb69e2fa6212c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-486482343069162220225 : Int) * (493293907299639993082927112544109309751698244580686795654308539626615804646602098515707300685591871 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-239978775844870968743794611273501869501517958360119258958505609345257261993063417427071982575222733697490951466571790975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F03AtanDown ^ 2)) * q11EdgeS001G027082F03AtanH1) = N3.frac (-239978775844870968743794611273501869501517958360119258958505609345257261993063417427071982575222733697490951466571790975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-239978775844870968743794611273501869501517958360119258958505609345257261993063417427071982575222733697490951466571790975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789259186738382781662808191586813727040984596472291775132688428473323544795677884460917157840560294451383407225647441118593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082F03AtanDown ^ 2)) * q11EdgeS001G027082F03AtanH1)) = N3.frac (1789259186738382781662808191586813727040984596472291775132688428473323544795677884460917157840560294451383407225647441118593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789259186738382781662808191586813727040984596472291775132688428473323544795677884460917157840560294451383407225647441118593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789259186738382781662808191586813727040984596472291775132688428473323544795677884460917157840560294451383407225647441118593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082F03AtanDown ^ 2)) * q11EdgeS001G027082F03AtanH1)) = q11EdgeS001G027082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F03AtanDown ^ 2) 0 5 q11EdgeS001G027082F03AtanH1 q11EdgeS001G027082F03AtanH0 q11EdgeS001G027082F03AtanH1_exact hBridge33
theorem q11EdgeS001G027082F03AtanP0_exact : (q11EdgeS001G027082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G027082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G027082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ee7d31d88bcd64ef : q11EdgeS001G027082F03AtanP1 = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G027082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F03AtanP1_exact : (q11EdgeS001G027082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G027082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G027082F03AtanP1 = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee7d31d88bcd64ef
  have hBridge2 : q11EdgeS001G027082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082F03AtanDown = N3.frac (22056344735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22056344735 : Int) * (22056344735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (486482343069162220225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanDown) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F03AtanDown ^ 2) = (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanDown) := pow_two q11EdgeS001G027082F03AtanDown
  have hBridge10 : (q11EdgeS001G027082F03AtanDown ^ 2) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (486482343069162220225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (486482343069162220225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F03AtanP0 * (q11EdgeS001G027082F03AtanDown ^ 2)) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (486482343069162220225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (486482343069162220225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F03AtanP0 * (q11EdgeS001G027082F03AtanDown ^ 2)) = q11EdgeS001G027082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F03AtanDown ^ 2) 0 q11EdgeS001G027082F03AtanP0 q11EdgeS001G027082F03AtanP1 q11EdgeS001G027082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_21812dfce281f941 : q11EdgeS001G027082F03AtanP2 = N3.frac (236665070118062046889063387056451399050625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G027082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F03AtanP2_exact : (q11EdgeS001G027082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G027082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G027082F03AtanP2 = N3.frac (236665070118062046889063387056451399050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_21812dfce281f941
  have hBridge2 : q11EdgeS001G027082F03AtanP1 = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee7d31d88bcd64ef
  have hBridge3 : q11EdgeS001G027082F03AtanDown = N3.frac (22056344735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22056344735 : Int) * (22056344735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (486482343069162220225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanDown) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F03AtanDown ^ 2) = (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanDown) := pow_two q11EdgeS001G027082F03AtanDown
  have hBridge10 : (q11EdgeS001G027082F03AtanDown ^ 2) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (486482343069162220225 : Int) * (486482343069162220225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (236665070118062046889063387056451399050625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F03AtanP1 * (q11EdgeS001G027082F03AtanDown ^ 2)) = N3.frac (236665070118062046889063387056451399050625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (236665070118062046889063387056451399050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (236665070118062046889063387056451399050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F03AtanP1 * (q11EdgeS001G027082F03AtanDown ^ 2)) = q11EdgeS001G027082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F03AtanDown ^ 2) 1 q11EdgeS001G027082F03AtanP1 q11EdgeS001G027082F03AtanP2 q11EdgeS001G027082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f80f8283737915de : q11EdgeS001G027082F03AtanP3 = N3.frac (115133377833662392889037891647894027995358731782523682173890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G027082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F03AtanP3_exact : (q11EdgeS001G027082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G027082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G027082F03AtanP3 = N3.frac (115133377833662392889037891647894027995358731782523682173890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f80f8283737915de
  have hBridge2 : q11EdgeS001G027082F03AtanP2 = N3.frac (236665070118062046889063387056451399050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_21812dfce281f941
  have hBridge3 : q11EdgeS001G027082F03AtanDown = N3.frac (22056344735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22056344735 : Int) * (22056344735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (486482343069162220225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanDown) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F03AtanDown ^ 2) = (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanDown) := pow_two q11EdgeS001G027082F03AtanDown
  have hBridge10 : (q11EdgeS001G027082F03AtanDown ^ 2) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (236665070118062046889063387056451399050625 : Int) * (486482343069162220225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (115133377833662392889037891647894027995358731782523682173890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F03AtanP2 * (q11EdgeS001G027082F03AtanDown ^ 2)) = N3.frac (115133377833662392889037891647894027995358731782523682173890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115133377833662392889037891647894027995358731782523682173890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (115133377833662392889037891647894027995358731782523682173890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F03AtanP2 * (q11EdgeS001G027082F03AtanDown ^ 2)) = q11EdgeS001G027082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F03AtanDown ^ 2) 2 q11EdgeS001G027082F03AtanP2 q11EdgeS001G027082F03AtanP3 q11EdgeS001G027082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9b6e2de25dc3bdaf : q11EdgeS001G027082F03AtanP4 = N3.frac (56010355413987225196625584379939730405411043884748003242361254388522905151312890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G027082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F03AtanP4_exact : (q11EdgeS001G027082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G027082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G027082F03AtanP4 = N3.frac (56010355413987225196625584379939730405411043884748003242361254388522905151312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9b6e2de25dc3bdaf
  have hBridge2 : q11EdgeS001G027082F03AtanP3 = N3.frac (115133377833662392889037891647894027995358731782523682173890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f80f8283737915de
  have hBridge3 : q11EdgeS001G027082F03AtanDown = N3.frac (22056344735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22056344735 : Int) * (22056344735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (486482343069162220225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanDown) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F03AtanDown ^ 2) = (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanDown) := pow_two q11EdgeS001G027082F03AtanDown
  have hBridge10 : (q11EdgeS001G027082F03AtanDown ^ 2) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115133377833662392889037891647894027995358731782523682173890625 : Int) * (486482343069162220225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (56010355413987225196625584379939730405411043884748003242361254388522905151312890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F03AtanP3 * (q11EdgeS001G027082F03AtanDown ^ 2)) = N3.frac (56010355413987225196625584379939730405411043884748003242361254388522905151312890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56010355413987225196625584379939730405411043884748003242361254388522905151312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (56010355413987225196625584379939730405411043884748003242361254388522905151312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F03AtanP3 * (q11EdgeS001G027082F03AtanDown ^ 2)) = q11EdgeS001G027082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F03AtanDown ^ 2) 3 q11EdgeS001G027082F03AtanP3 q11EdgeS001G027082F03AtanP4 q11EdgeS001G027082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_acda7f8c9500d8e7 : q11EdgeS001G027082F03AtanP5 = N3.frac (27248048937933040821745755497282969840167416213654197730719580806224858332203733435884623464287587890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G027082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F03AtanP5_exact : (q11EdgeS001G027082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G027082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G027082F03AtanP5 = N3.frac (27248048937933040821745755497282969840167416213654197730719580806224858332203733435884623464287587890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_acda7f8c9500d8e7
  have hBridge2 : q11EdgeS001G027082F03AtanP4 = N3.frac (56010355413987225196625584379939730405411043884748003242361254388522905151312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9b6e2de25dc3bdaf
  have hBridge3 : q11EdgeS001G027082F03AtanDown = N3.frac (22056344735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22056344735 : Int) * (22056344735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (486482343069162220225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanDown) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F03AtanDown ^ 2) = (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanDown) := pow_two q11EdgeS001G027082F03AtanDown
  have hBridge10 : (q11EdgeS001G027082F03AtanDown ^ 2) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56010355413987225196625584379939730405411043884748003242361254388522905151312890625 : Int) * (486482343069162220225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (27248048937933040821745755497282969840167416213654197730719580806224858332203733435884623464287587890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F03AtanP4 * (q11EdgeS001G027082F03AtanDown ^ 2)) = N3.frac (27248048937933040821745755497282969840167416213654197730719580806224858332203733435884623464287587890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27248048937933040821745755497282969840167416213654197730719580806224858332203733435884623464287587890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (27248048937933040821745755497282969840167416213654197730719580806224858332203733435884623464287587890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F03AtanP4 * (q11EdgeS001G027082F03AtanDown ^ 2)) = q11EdgeS001G027082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F03AtanDown ^ 2) 4 q11EdgeS001G027082F03AtanP4 q11EdgeS001G027082F03AtanP5 q11EdgeS001G027082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_32a736be021c338d : q11EdgeS001G027082F03AtanP6 = N3.frac (13255694691388862837424422810240844212505069301102374594863732022037820961733351298077892722039250828577938310800449462890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G027082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F03AtanP6_exact : (q11EdgeS001G027082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G027082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G027082F03AtanP6 = N3.frac (13255694691388862837424422810240844212505069301102374594863732022037820961733351298077892722039250828577938310800449462890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_32a736be021c338d
  have hBridge2 : q11EdgeS001G027082F03AtanP5 = N3.frac (27248048937933040821745755497282969840167416213654197730719580806224858332203733435884623464287587890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_acda7f8c9500d8e7
  have hBridge3 : q11EdgeS001G027082F03AtanDown = N3.frac (22056344735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22056344735 : Int) * (22056344735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (486482343069162220225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanDown) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F03AtanDown ^ 2) = (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanDown) := pow_two q11EdgeS001G027082F03AtanDown
  have hBridge10 : (q11EdgeS001G027082F03AtanDown ^ 2) = N3.frac (486482343069162220225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27248048937933040821745755497282969840167416213654197730719580806224858332203733435884623464287587890625 : Int) * (486482343069162220225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (13255694691388862837424422810240844212505069301102374594863732022037820961733351298077892722039250828577938310800449462890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F03AtanP5 * (q11EdgeS001G027082F03AtanDown ^ 2)) = N3.frac (13255694691388862837424422810240844212505069301102374594863732022037820961733351298077892722039250828577938310800449462890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13255694691388862837424422810240844212505069301102374594863732022037820961733351298077892722039250828577938310800449462890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (13255694691388862837424422810240844212505069301102374594863732022037820961733351298077892722039250828577938310800449462890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F03AtanP5 * (q11EdgeS001G027082F03AtanDown ^ 2)) = q11EdgeS001G027082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F03AtanDown ^ 2) 5 q11EdgeS001G027082F03AtanP5 q11EdgeS001G027082F03AtanP6 q11EdgeS001G027082F03AtanP5_exact hBridge19
def q11EdgeS001G027082F03AtanSeries : QI := ⟨((620225763240659259810077040234503712661549326466371542932591735438012972589930209553715329824137184107567037896079395425803453466410153296897603696567723065365 : Rat) / (9009 * 2 ^ 520)), ((620225763268783092500279042077156364626585024288870005993843680325429206411768892270026438863528539044642927386495144562664287396592473615777307102327149854699 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G027082F03AtanShifted : QI := ⟨((620225763240659259810077040234503712661549326466371542932591735438012972589930209553715329824137184107567037896079395425803453466410153296897603696567723065365 : Rat) / (9009 * 2 ^ 520)), ((620225763268783092500279042077156364626585024288870005993843680325429206411768892270026438863528539044642927386495144562664287396592473615777307102327149854699 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G027082F03AtanPositive : QI := ⟨((4573125257611809250372542577914049123775471578627977146027911644136495895740603117742673563152998506536516604576926657494157479502030907605306738139168657063073986662493655557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4573125257614491348078842780011269001902637903107062032750209579759177878725615695369456696219887798621306475697113783591964122997924094932121464337411134947328699582891093499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G027082F03AtanValue : QI := ⟨((426263859821 : Rat) / 274877906944), ((852527719643 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_26704cbadcba4d9f : q11EdgeS001G027082F03AtanSeries.lo = N3.frac (620225763240659259810077040234503712661549326466371542932591735438012972589930209553715329824137184107567037896079395425803453466410153296897603696567723065365) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_000223004737a05a : q11EdgeS001G027082F03AtanSeries.hi = N3.frac (620225763268783092500279042077156364626585024288870005993843680325429206411768892270026438863528539044642927386495144562664287396592473615777307102327149854699) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F03AtanSeries_exact : atser q11EdgeS001G027082F03AtanRatio = q11EdgeS001G027082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G027082F03AtanRatio q11EdgeS001G027082F03AtanDown q11EdgeS001G027082F03AtanUp q11EdgeS001G027082F03AtanH0 q11EdgeS001G027082F03AtanP6 q11EdgeS001G027082F03AtanSeries
    q11EdgeS001G027082F03AtanDown_exact q11EdgeS001G027082F03AtanUp_exact q11EdgeS001G027082F03AtanH0_exact q11EdgeS001G027082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F03AtanDown = N3.frac (22056344735) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G027082F03AtanUp = N3.frac (689260773) (34359738368) := rfl
  have hBridge6 : q11EdgeS001G027082F03AtanH0 = N3.frac (1789259186738382781662808191586813727040984596472291775132688428473323544795677884460917157840560294451383407225647441118593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7df692bcbe9cfe65
  have hBridge7 : q11EdgeS001G027082F03AtanP6 = N3.frac (13255694691388862837424422810240844212505069301102374594863732022037820961733351298077892722039250828577938310800449462890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_32a736be021c338d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (22056344735 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22056344735 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G027082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (22056344735 : Int) * (1789259186738382781662808191586813727040984596472291775132688428473323544795677884460917157840560294451383407225647441118593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (39464517442967510888743134001820690243846147733617732267831676345753013855205686557685488467607806019972820127427769894882301226157855 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanH0) = N3.frac (39464517442967510888743134001820690243846147733617732267831676345753013855205686557685488467607806019972820127427769894882301226157855) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22056344735 : Int) * (13255694691388862837424422810240844212505069301102374594863732022037820961733351298077892722039250828577938310800449462890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (292372171815182194681863329011069548328441406440179489591420433826724796340200039377265744759645248476249397198578287146461214599609375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanP6) = N3.frac (292372171815182194681863329011069548328441406440179489591420433826724796340200039377265744759645248476249397198578287146461214599609375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (292372171815182194681863329011069548328441406440179489591420433826724796340200039377265744759645248476249397198578287146461214599609375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (292372171815182194681863329011069548328441406440179489591420433826724796340200039377265744759645248476249397198578287146461214599609375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanP6) / (13 : Rat)) = N3.frac (292372171815182194681863329011069548328441406440179489591420433826724796340200039377265744759645248476249397198578287146461214599609375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((39464517442967510888743134001820690243846147733617732267831676345753013855205686557685488467607806019972820127427769894882301226157855 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (292372171815182194681863329011069548328441406440179489591420433826724796340200039377265744759645248476249397198578287146461214599609375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (620225763240659259810077040234503712661549326466371542932591735438012972589930209553715329824137184107567037896079395425803453466410153296897603696567723065365 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanH0) - ((q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanP6) / (13 : Rat))) = N3.frac (620225763240659259810077040234503712661549326466371542932591735438012972589930209553715329824137184107567037896079395425803453466410153296897603696567723065365) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((39464517442967510888743134001820690243846147733617732267831676345753013855205686557685488467607806019972820127427769894882301226157855 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (292372171815182194681863329011069548328441406440179489591420433826724796340200039377265744759645248476249397198578287146461214599609375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (620225763240659259810482268064639555183378389040380885326574955227339061362503918274999170391864701362143928218316263740191535130927382802882598940002781659115 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanH0) + ((q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanP6) / (13 : Rat))) = N3.frac (620225763240659259810482268064639555183378389040380885326574955227339061362503918274999170391864701362143928218316263740191535130927382802882598940002781659115) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((689260773 : Int) * 1099511627776 - (22056344735 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G027082F03AtanUp - q11EdgeS001G027082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((620225763240659259810482268064639555183378389040380885326574955227339061362503918274999170391864701362143928218316263740191535130927382802882598940002781659115 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (620225763268783092500279042077156364626585024288870005993843680325429206411768892270026438863528539044642927386495144562664287396592473615777307102327149854699 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanH0) + ((q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G027082F03AtanUp - q11EdgeS001G027082F03AtanDown)) = N3.frac (620225763268783092500279042077156364626585024288870005993843680325429206411768892270026438863528539044642927386495144562664287396592473615777307102327149854699) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G027082F03AtanSeries.lo = N3.frac (620225763240659259810077040234503712661549326466371542932591735438012972589930209553715329824137184107567037896079395425803453466410153296897603696567723065365) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26704cbadcba4d9f
  have hBridge52 : q11EdgeS001G027082F03AtanSeries.hi = N3.frac (620225763268783092500279042077156364626585024288870005993843680325429206411768892270026438863528539044642927386495144562664287396592473615777307102327149854699) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_000223004737a05a
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (620225763240659259810077040234503712661549326466371542932591735438012972589930209553715329824137184107567037896079395425803453466410153296897603696567723065365 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (620225763240659259810077040234503712661549326466371542932591735438012972589930209553715329824137184107567037896079395425803453466410153296897603696567723065365 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanH0) - ((q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanP6) / (13 : Rat))) = q11EdgeS001G027082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (620225763268783092500279042077156364626585024288870005993843680325429206411768892270026438863528539044642927386495144562664287396592473615777307102327149854699 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (620225763268783092500279042077156364626585024288870005993843680325429206411768892270026438863528539044642927386495144562664287396592473615777307102327149854699 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanH0) + ((q11EdgeS001G027082F03AtanDown * q11EdgeS001G027082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G027082F03AtanUp - q11EdgeS001G027082F03AtanDown)) = q11EdgeS001G027082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_45f84a8aa24d9599 : q11EdgeS001G027082F03AtanShifted.lo = N3.frac (620225763240659259810077040234503712661549326466371542932591735438012972589930209553715329824137184107567037896079395425803453466410153296897603696567723065365) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2353d1ae978a4ae8 : q11EdgeS001G027082F03AtanShifted.hi = N3.frac (620225763268783092500279042077156364626585024288870005993843680325429206411768892270026438863528539044642927386495144562664287396592473615777307102327149854699) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F03AtanShifted_exact : atanS q11EdgeS001G027082F03AtanReduced = q11EdgeS001G027082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G027082F03AtanReduced q11EdgeS001G027082F03AtanRatio q11EdgeS001G027082F03AtanIndex q11EdgeS001G027082F03AtanSeries q11EdgeS001G027082F03AtanShifted
    q11EdgeS001G027082F03AtanIndex_exact q11EdgeS001G027082F03AtanRatio_exact q11EdgeS001G027082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F03AtanSeries.lo = N3.frac (620225763240659259810077040234503712661549326466371542932591735438012972589930209553715329824137184107567037896079395425803453466410153296897603696567723065365) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26704cbadcba4d9f
  have hBridge5 : q11EdgeS001G027082F03AtanSeries.hi = N3.frac (620225763268783092500279042077156364626585024288870005993843680325429206411768892270026438863528539044642927386495144562664287396592473615777307102327149854699) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_000223004737a05a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (620225763240659259810077040234503712661549326466371542932591735438012972589930209553715329824137184107567037896079395425803453466410153296897603696567723065365 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (620225763240659259810077040234503712661549326466371542932591735438012972589930209553715329824137184107567037896079395425803453466410153296897603696567723065365 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G027082F03AtanSeries.lo) = N3.frac (620225763240659259810077040234503712661549326466371542932591735438012972589930209553715329824137184107567037896079395425803453466410153296897603696567723065365) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (620225763268783092500279042077156364626585024288870005993843680325429206411768892270026438863528539044642927386495144562664287396592473615777307102327149854699 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (620225763268783092500279042077156364626585024288870005993843680325429206411768892270026438863528539044642927386495144562664287396592473615777307102327149854699 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G027082F03AtanSeries.hi) = N3.frac (620225763268783092500279042077156364626585024288870005993843680325429206411768892270026438863528539044642927386495144562664287396592473615777307102327149854699) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G027082F03AtanShifted.lo = N3.frac (620225763240659259810077040234503712661549326466371542932591735438012972589930209553715329824137184107567037896079395425803453466410153296897603696567723065365) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45f84a8aa24d9599
  have hBridge17 : q11EdgeS001G027082F03AtanShifted.hi = N3.frac (620225763268783092500279042077156364626585024288870005993843680325429206411768892270026438863528539044642927386495144562664287396592473615777307102327149854699) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2353d1ae978a4ae8
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (620225763240659259810077040234503712661549326466371542932591735438012972589930209553715329824137184107567037896079395425803453466410153296897603696567723065365 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (620225763240659259810077040234503712661549326466371542932591735438012972589930209553715329824137184107567037896079395425803453466410153296897603696567723065365 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G027082F03AtanSeries.lo) = q11EdgeS001G027082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (620225763268783092500279042077156364626585024288870005993843680325429206411768892270026438863528539044642927386495144562664287396592473615777307102327149854699 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (620225763268783092500279042077156364626585024288870005993843680325429206411768892270026438863528539044642927386495144562664287396592473615777307102327149854699 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G027082F03AtanSeries.hi) = q11EdgeS001G027082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G027082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_78573fc28c2f86d9 : q11EdgeS001G027082F03AtanPositive.lo = N3.frac (4573125257611809250372542577914049123775471578627977146027911644136495895740603117742673563152998506536516604576926657494157479502030907605306738139168657063073986662493655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d741d91f301e95b0 : q11EdgeS001G027082F03AtanPositive.hi = N3.frac (4573125257614491348078842780011269001902637903107062032750209579759177878725615695369456696219887798621306475697113783591964122997924094932121464337411134947328699582891093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F03AtanPositive_exact : atanP q11EdgeS001G027082F03AtanMagnitude = q11EdgeS001G027082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G027082F03AtanMagnitude q11EdgeS001G027082F03AtanReduced q11EdgeS001G027082F03AtanShifted q11EdgeS001G027082F03AtanPositive
    q11EdgeS001G027082F03AtanReduced_exact q11EdgeS001G027082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F03AtanMagnitude = N3.frac (1848560818531686524229) (37082367887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt7 : (1 : Int) * 37082367887500000000 < (1848560818531686524229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1811478450644186524228 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G027082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G027082F03AtanShifted.lo = N3.frac (620225763240659259810077040234503712661549326466371542932591735438012972589930209553715329824137184107567037896079395425803453466410153296897603696567723065365) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45f84a8aa24d9599
  have hBridge24 : q11EdgeS001G027082F03AtanShifted.hi = N3.frac (620225763268783092500279042077156364626585024288870005993843680325429206411768892270026438863528539044642927386495144562664287396592473615777307102327149854699) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2353d1ae978a4ae8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (620225763268783092500279042077156364626585024288870005993843680325429206411768892270026438863528539044642927386495144562664287396592473615777307102327149854699 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4573125257611809250372542577914049123775471578627977146027911644136495895740603117742673563152998506536516604576926657494157479502030907605306738139168657063073986662493655557 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082F03AtanShifted.hi) = N3.frac (4573125257611809250372542577914049123775471578627977146027911644136495895740603117742673563152998506536516604576926657494157479502030907605306738139168657063073986662493655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (620225763240659259810077040234503712661549326466371542932591735438012972589930209553715329824137184107567037896079395425803453466410153296897603696567723065365 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4573125257614491348078842780011269001902637903107062032750209579759177878725615695369456696219887798621306475697113783591964122997924094932121464337411134947328699582891093499 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082F03AtanShifted.lo) = N3.frac (4573125257614491348078842780011269001902637903107062032750209579759177878725615695369456696219887798621306475697113783591964122997924094932121464337411134947328699582891093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G027082F03AtanPositive.lo = N3.frac (4573125257611809250372542577914049123775471578627977146027911644136495895740603117742673563152998506536516604576926657494157479502030907605306738139168657063073986662493655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78573fc28c2f86d9
  have hBridge46 : q11EdgeS001G027082F03AtanPositive.hi = N3.frac (4573125257614491348078842780011269001902637903107062032750209579759177878725615695369456696219887798621306475697113783591964122997924094932121464337411134947328699582891093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d741d91f301e95b0
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4573125257611809250372542577914049123775471578627977146027911644136495895740603117742673563152998506536516604576926657494157479502030907605306738139168657063073986662493655557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4573125257611809250372542577914049123775471578627977146027911644136495895740603117742673563152998506536516604576926657494157479502030907605306738139168657063073986662493655557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082F03AtanShifted.hi) = q11EdgeS001G027082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4573125257614491348078842780011269001902637903107062032750209579759177878725615695369456696219887798621306475697113783591964122997924094932121464337411134947328699582891093499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4573125257614491348078842780011269001902637903107062032750209579759177878725615695369456696219887798621306475697113783591964122997924094932121464337411134947328699582891093499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082F03AtanShifted.lo) = q11EdgeS001G027082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G027082F03AtanValue_exact : atanI q11EdgeS001G027082F03AtanArgument = q11EdgeS001G027082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G027082F03AtanArgument q11EdgeS001G027082F03AtanMagnitude q11EdgeS001G027082F03AtanPositive q11EdgeS001G027082F03AtanValue
    q11EdgeS001G027082F03AtanMagnitude_exact q11EdgeS001G027082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F03AtanArgument = N3.frac (1848560818531686524229) (37082367887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt7 : (0 : Int) * 37082367887500000000 ≤ (1848560818531686524229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1848560818531686524229 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G027082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082F03AtanPositive.lo = N3.frac (4573125257611809250372542577914049123775471578627977146027911644136495895740603117742673563152998506536516604576926657494157479502030907605306738139168657063073986662493655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78573fc28c2f86d9
  have hBridge10 : q11EdgeS001G027082F03AtanPositive.hi = N3.frac (4573125257614491348078842780011269001902637903107062032750209579759177878725615695369456696219887798621306475697113783591964122997924094932121464337411134947328699582891093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d741d91f301e95b0
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1705055439284 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4573125257611809250372542577914049123775471578627977146027911644136495895740603117742673563152998506536516604576926657494157479502030907605306738139168657063073986662493655557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 466317118114965452720526005235899295527166660827576555529583703090095444724670839556100515247121136960681765171525935093653950217866737450597856191990872000112748749737951232 rfl
  have hInt13 : (4573125257611809250372542577914049123775471578627977146027911644136495895740603117742673563152998506536516604576926657494157479502030907605306738139168657063073986662493655557 : Int) * 1099511627776 < ((1705055439284 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2482680480538668757974356592636084780704806158452620513315913490427711492456300466938237510929285918216552048558992932878549876204321413151145814313277966399887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G027082F03AtanPositive.lo) = N3.frac (1705055439284) 1099511627776 := root129_rdn_cert (1705055439284 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1705055439286 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4573125257614491348078842780011269001902637903107062032750209579759177878725615695369456696219887798621306475697113783591964122997924094932121464337411134947328699582891093499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 466317134369742420457640611148898973584812908461751958423609768211003145801581185978419118002337888057647500959760640597891692530632282246193114551301957305878453218101428223 rfl
  have hInt17 : (4573125257614491348078842780011269001902637903107062032750209579759177878725615695369456696219887798621306475697113783591964122997924094932121464337411134947328699582891093499 : Int) * 1099511627776 ≤ (1705055439286 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2482680464283891790237241986723085102647159910818445110421887425306803791379390120515918908174069167119586312770758227374312133891555868355550555953966881094121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G027082F03AtanPositive.hi) = N3.frac (1705055439286) 1099511627776 := root129_rup_cert (1705055439286 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G027082F03AtanValue.lo = N3.frac (426263859821) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G027082F03AtanValue.hi = N3.frac (852527719643) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1705055439284 : Int) * 274877906944 = (426263859821 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G027082F03AtanPositive.lo) = q11EdgeS001G027082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1705055439286 : Int) * 549755813888 = (852527719643 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G027082F03AtanPositive.hi) = q11EdgeS001G027082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G027082F03 : EV := ⟨⟨((2614713841533 : Rat) / 549755813888), ((2614713841537 : Rat) / 549755813888)⟩, ⟨((3903437475497 : Rat) / 2199023255552), ((3903437475499 : Rat) / 2199023255552)⟩, ⟨((426263859821 : Rat) / 274877906944), ((852527719643 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G027082F03AtU_exact : edge q11EdgeS001G027082F03U q11EdgeS001G027082Y = q11EdgeS001G027082F03 := by
  refine q11Edge082_exact q11EdgeS001G027082F03U q11EdgeS001G027082Y q11EdgeS001G027082F03LogArgument q11EdgeS001G027082F03AtanArgument q11EdgeS001G027082F03LogValue q11EdgeS001G027082F03AtanValue q11EdgeS001G027082F03
    q11EdgeS001G027082F03LogArgument_exact q11EdgeS001G027082F03AtanArgument_exact q11EdgeS001G027082F03LogValue_exact q11EdgeS001G027082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F03U = N3.frac (1848560818531686524229) (313339100403512605000) := rfl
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
  have hInt18 : (0 : Int) * 313339100403512605000 ≤ (1848560818531686524229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1848560818531686524229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G027082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62667820080702521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62667820080702520 rfl
  have hInt22 : (0 : Int) * 62667820080702521 ≤ (7416473577500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7416473577500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G027082F03LogValue.lo = N3.frac (3903437475497) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G027082F03LogValue.hi = N3.frac (3903437475499) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3903437475497 : Int) * (2199023255552 : Int) = (3903437475497 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F03LogValue.lo) = N3.frac (3903437475497) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3903437475499 : Int) * (2199023255552 : Int) = (3903437475499 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F03LogValue.hi) = N3.frac (3903437475499) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G027082F03AtanValue.lo = N3.frac (426263859821) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G027082F03AtanValue.hi = N3.frac (852527719643) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3903437475497 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1704414219945 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F03LogValue.lo) - (1 : Rat)) = N3.frac (1704414219945) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (137807993732213457100673646592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1848560818531686524229 : Int) * (1704414219945 : Int) * (137807993732213457100673646592000 : Int) = (630142669107715037491807875509481 : Int) * 313339100403512605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F03LogValue.lo) - (1 : Rat))) = N3.frac (630142669107715037491807875509481) (137807993732213457100673646592000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538312475516458816799506432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7416473577500000 : Int) * (426263859821 : Int) * (538312475516458816799506432 : Int) = (98792957918925324363359375 : Int) * 62667820080702521 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G027082Y * q11EdgeS001G027082F03AtanValue.lo) = N3.frac (98792957918925324363359375) (538312475516458816799506432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (137807993732213457100673646592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538312475516458816799506432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (137807993732213457100673646592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((630142669107715037491807875509481 : Int) * 538312475516458816799506432 + (98792957918925324363359375 : Int) * 137807993732213457100673646592000) * (137807993732213457100673646592000 : Int) = (655433666334959920528827875509481 : Int) * 137807993732213457100673646592000 * 538312475516458816799506432 := rfl
  have hBridge57 : ((q11EdgeS001G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F03AtanValue.lo)) = N3.frac (655433666334959920528827875509481) (137807993732213457100673646592000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3903437475499 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1704414219947 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F03LogValue.hi) - (1 : Rat)) = N3.frac (1704414219947) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1848560818531686524229 : Int) * (1704414219947 : Int) * (689039968661067285503368232960000 : Int) = (3150713345542272309096102750595863 : Int) * 313339100403512605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F03LogValue.hi) - (1 : Rat))) = N3.frac (3150713345542272309096102750595863) (689039968661067285503368232960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1076624951032917633599012864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7416473577500000 : Int) * (852527719643 : Int) * (1076624951032917633599012864 : Int) = (197585915838082413526015625 : Int) * 62667820080702521 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G027082Y * q11EdgeS001G027082F03AtanValue.hi) = N3.frac (197585915838082413526015625) (1076624951032917633599012864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1076624951032917633599012864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3150713345542272309096102750595863 : Int) * 1076624951032917633599012864 + (197585915838082413526015625 : Int) * 689039968661067285503368232960000) * (689039968661067285503368232960000 : Int) = (3277168331678645053752752750595863 : Int) * 689039968661067285503368232960000 * 1076624951032917633599012864 := rfl
  have hBridge77 : ((q11EdgeS001G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F03AtanValue.hi)) = N3.frac (3277168331678645053752752750595863) (689039968661067285503368232960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (137807993732213457100673646592000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5229427683066 : Int) * 137807993732213457100673646592000 ≤ (655433666334959920528827875509481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120565262649362529345472619872256 rfl
  have hInt80 : (655433666334959920528827875509481 : Int) * 1099511627776 < ((5229427683066 : Int)+1) * 137807993732213457100673646592000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17242731082850927755201026719743 rfl
  have hBridge81 : (rdn ((q11EdgeS001G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F03AtanValue.lo))) = N3.frac (5229427683066) 1099511627776 := root129_rdn_cert (5229427683066 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (689039968661067285503368232960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5229427683074 : Int)-1) * 689039968661067285503368232960000 < (3277168331678645053752752750595863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7664740583855222955768375410687 rfl
  have hInt84 : (3277168331678645053752752750595863 : Int) * 1099511627776 ≤ (5229427683074 : Int) * 689039968661067285503368232960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 681375228077212062547599857549312 rfl
  have hBridge85 : (rup ((q11EdgeS001G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F03AtanValue.hi))) = N3.frac (5229427683074) 1099511627776 := root129_rup_cert (5229427683074 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G027082F03.g.lo = N3.frac (2614713841533) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5229427683066 : Int) * 549755813888 = (2614713841533 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F03AtanValue.lo))) = q11EdgeS001G027082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G027082F03.g.hi = N3.frac (2614713841537) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5229427683074 : Int) * 549755813888 = (2614713841537 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F03AtanValue.hi))) = q11EdgeS001G027082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G027082F03.l.lo = N3.frac (3903437475497) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3903437475497 : Int) * 2199023255552 = (3903437475497 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F03LogValue.lo) = q11EdgeS001G027082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G027082F03.l.hi = N3.frac (3903437475499) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3903437475499 : Int) * 2199023255552 = (3903437475499 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F03LogValue.hi) = q11EdgeS001G027082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G027082F03.a.lo = N3.frac (426263859821) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (426263859821 : Int) * 274877906944 = (426263859821 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G027082F03AtanValue.lo = q11EdgeS001G027082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G027082F03.a.hi = N3.frac (852527719643) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (852527719643 : Int) * 549755813888 = (852527719643 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G027082F03AtanValue.hi = q11EdgeS001G027082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G027082F03_exact : edge (q11EdgeS001G027082X + frequencyEdge 3) q11EdgeS001G027082Y = q11EdgeS001G027082F03 := by
  rw [q11EdgeS001G027082F03U_exact]
  exact q11EdgeS001G027082F03AtU_exact

end Li2Lean.P0.Q11Data
end
