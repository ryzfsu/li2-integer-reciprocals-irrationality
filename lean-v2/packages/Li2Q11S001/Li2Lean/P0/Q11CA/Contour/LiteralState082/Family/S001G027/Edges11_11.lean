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
def q11EdgeS001G027082F02U : Rat := ((1535221718128173919229 : Rat) / 313339100403512605000)
def q11EdgeS001G027082F02LogArgument : Rat := ((2358280825820566184192162034414522215954441 : Rat) / 98181391841682553141533422393886025000000)
def q11EdgeS001G027082F02AtanArgument : Rat := ((1535221718128173919229 : Rat) / 37082367887500000000)
theorem q11EdgeS001G027082F02U_exact : q11EdgeS001G027082X + frequencyEdge 2 = q11EdgeS001G027082F02U := by
  have hBridge1 : q11EdgeS001G027082X = N3.frac (751873967119392406729) (313339100403512605000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751873967119392406729 : Int) * 2 + (5 : Int) * 313339100403512605000) * (313339100403512605000 : Int) = (1535221718128173919229 : Int) * 313339100403512605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G027082X + frequencyEdge 2) = N3.frac (1535221718128173919229) (313339100403512605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G027082F02U = N3.frac (1535221718128173919229) (313339100403512605000) := rfl
  have hInt9 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1535221718128173919229 : Int) * 313339100403512605000 = (1535221718128173919229 : Int) * 313339100403512605000 := rfl
  have hBridge12 : (q11EdgeS001G027082X + frequencyEdge 2) = q11EdgeS001G027082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G027082F02LogArgument_exact : q11EdgeS001G027082F02U ^ 2 + q11EdgeS001G027082Y ^ 2 = q11EdgeS001G027082F02LogArgument := by
  have hBridge1 : q11EdgeS001G027082F02U = N3.frac (1535221718128173919229) (313339100403512605000) := rfl
  have hInt2 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1535221718128173919229 : Int) * (1535221718128173919229 : Int) * (98181391841682553141533422393886025000000 : Int) = (2356905723812422292979505784414522215954441 : Int) * 313339100403512605000 * 313339100403512605000 := rfl
  have hBridge6 : (q11EdgeS001G027082F02U * q11EdgeS001G027082F02U) = N3.frac (2356905723812422292979505784414522215954441) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F02U ^ 2) = (q11EdgeS001G027082F02U * q11EdgeS001G027082F02U) := pow_two q11EdgeS001G027082F02U
  have hBridge8 : (q11EdgeS001G027082F02U ^ 2) = N3.frac (2356905723812422292979505784414522215954441) (98181391841682553141533422393886025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2356905723812422292979505784414522215954441 : Int) * 3927255673667302125661336895755441 + (55004080325755648506250000000000 : Int) * 98181391841682553141533422393886025000000) * (98181391841682553141533422393886025000000 : Int) = (2358280825820566184192162034414522215954441 : Int) * 98181391841682553141533422393886025000000 * 3927255673667302125661336895755441 := rfl
  have hBridge21 : ((q11EdgeS001G027082F02U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = N3.frac (2358280825820566184192162034414522215954441) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G027082F02LogArgument = N3.frac (2358280825820566184192162034414522215954441) (98181391841682553141533422393886025000000) := rfl
  have hInt23 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2358280825820566184192162034414522215954441 : Int) * 98181391841682553141533422393886025000000 = (2358280825820566184192162034414522215954441 : Int) * 98181391841682553141533422393886025000000 := rfl
  have hBridge26 : ((q11EdgeS001G027082F02U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = q11EdgeS001G027082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G027082F02AtanArgument_exact : q11EdgeS001G027082F02U / q11EdgeS001G027082Y = q11EdgeS001G027082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G027082F02U = N3.frac (1535221718128173919229) (313339100403512605000) := rfl
  have hBridge2 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7416473577500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1535221718128173919229 : Int) * 62667820080702521 * (37082367887500000000 : Int) = (1535221718128173919229 : Int) * 313339100403512605000 * (7416473577500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G027082F02U / q11EdgeS001G027082Y) = N3.frac (1535221718128173919229) (37082367887500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G027082F02AtanArgument = N3.frac (1535221718128173919229) (37082367887500000000) := rfl
  have hInt10 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1535221718128173919229 : Int) * 37082367887500000000 = (1535221718128173919229 : Int) * 37082367887500000000 := rfl
  have hBridge13 : (q11EdgeS001G027082F02U / q11EdgeS001G027082Y) = q11EdgeS001G027082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G027082F02LogK : Int := 5
def q11EdgeS001G027082F02LogDown : Rat := ((825308244805 : Rat) / 1099511627776)
def q11EdgeS001G027082F02LogUp : Rat := ((412654122403 : Rat) / 549755813888)
def q11EdgeS001G027082F02LogY : Rat := ((-274203382971 : Rat) / 1924819872581)
theorem q11EdgeS001G027082F02LogK_exact : logRed q11EdgeS001G027082F02LogArgument = q11EdgeS001G027082F02LogK := by
  have hBridge1 : q11EdgeS001G027082F02LogArgument = N3.frac (2358280825820566184192162034414522215954441) (98181391841682553141533422393886025000000) := rfl
  have hInt2 : (98181391841682553141533422393886025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-34729587134850712132255098312135505064839 : Int) * 2358280825820566184192162034414522215954441 + (834191875797097849449693106404342234968559 : Int) * 98181391841682553141533422393886025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G027082F02LogArgument.num = (2358280825820566184192162034414522215954441 : Int) ∧ q11EdgeS001G027082F02LogArgument.den = (98181391841682553141533422393886025000000 : Nat) := N3.canonical hInt2 (-34729587134850712132255098312135505064839) (834191875797097849449693106404342234968559) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2358280825820566184192162034414522215954441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2358280825820566184192162034414522215954441 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2358280825820566184192162034414522215954441 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98181391841682553141533422393886025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98181391841682553141533422393886025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98181391841682553141533422393886025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1570902269466920850264534758302176400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2358280825820566184192162034414522215954441 : Int) * 1 * (1570902269466920850264534758302176400000000 : Int) = (2358280825820566184192162034414522215954441 : Int) * 98181391841682553141533422393886025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G027082F02LogArgument / pow2z (4 : Int)) = N3.frac (2358280825820566184192162034414522215954441) (1570902269466920850264534758302176400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1570902269466920850264534758302176400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570902269466920850264534758302176399999999 rfl
  have hInt41 : (4 : Int) * 1570902269466920850264534758302176400000000 < (2358280825820566184192162034414522215954441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 791233399594015151518347070034861047863322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G027082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G027082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G027082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2358280825820566184192162034414522215954441 : Int) - (Nat.log2 98181391841682553141533422393886025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G027082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G027082F02LogDown_exact : rdn (q11EdgeS001G027082F02LogArgument / pow2z q11EdgeS001G027082F02LogK) = q11EdgeS001G027082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G027082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G027082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F02LogArgument = N3.frac (2358280825820566184192162034414522215954441) (98181391841682553141533422393886025000000) := rfl
  have hInt10 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3141804538933841700529069516604352800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2358280825820566184192162034414522215954441 : Int) * 1 * (3141804538933841700529069516604352800000000 : Int) = (2358280825820566184192162034414522215954441 : Int) * 98181391841682553141533422393886025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F02LogArgument / pow2z q11EdgeS001G027082F02LogK) = N3.frac (2358280825820566184192162034414522215954441) (3141804538933841700529069516604352800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3141804538933841700529069516604352800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (825308244805 : Int) * 3141804538933841700529069516604352800000000 ≤ (2358280825820566184192162034414522215954441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3029076199702315411290839806394817366153216 rfl
  have hInt18 : (2358280825820566184192162034414522215954441 : Int) * 1099511627776 < ((825308244805 : Int)+1) * 3141804538933841700529069516604352800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112728339231526289238229710209535433846783 rfl
  have hBridge19 : (rdn (q11EdgeS001G027082F02LogArgument / pow2z q11EdgeS001G027082F02LogK)) = N3.frac (825308244805) 1099511627776 := root129_rdn_cert (825308244805 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082F02LogDown = N3.frac (825308244805) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825308244805 : Int) * 1099511627776 = (825308244805 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G027082F02LogArgument / pow2z q11EdgeS001G027082F02LogK)) = q11EdgeS001G027082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082F02LogUp_exact : rup (q11EdgeS001G027082F02LogArgument / pow2z q11EdgeS001G027082F02LogK) = q11EdgeS001G027082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G027082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G027082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F02LogArgument = N3.frac (2358280825820566184192162034414522215954441) (98181391841682553141533422393886025000000) := rfl
  have hInt10 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3141804538933841700529069516604352800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2358280825820566184192162034414522215954441 : Int) * 1 * (3141804538933841700529069516604352800000000 : Int) = (2358280825820566184192162034414522215954441 : Int) * 98181391841682553141533422393886025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F02LogArgument / pow2z q11EdgeS001G027082F02LogK) = N3.frac (2358280825820566184192162034414522215954441) (3141804538933841700529069516604352800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3141804538933841700529069516604352800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((825308244806 : Int)-1) * 3141804538933841700529069516604352800000000 < (2358280825820566184192162034414522215954441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3029076199702315411290839806394817366153215 rfl
  have hInt18 : (2358280825820566184192162034414522215954441 : Int) * 1099511627776 ≤ (825308244806 : Int) * 3141804538933841700529069516604352800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112728339231526289238229710209535433846784 rfl
  have hBridge19 : (rup (q11EdgeS001G027082F02LogArgument / pow2z q11EdgeS001G027082F02LogK)) = N3.frac (825308244806) 1099511627776 := root129_rup_cert (825308244806 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082F02LogUp = N3.frac (412654122403) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825308244806 : Int) * 549755813888 = (412654122403 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G027082F02LogArgument / pow2z q11EdgeS001G027082F02LogK)) = q11EdgeS001G027082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082F02LogY_exact : logCoordinate q11EdgeS001G027082F02LogDown = q11EdgeS001G027082F02LogY := by
  have hBridge1 : q11EdgeS001G027082F02LogDown = N3.frac (825308244805) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((825308244805 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-274203382971 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G027082F02LogDown - (1 : Rat)) = N3.frac (-274203382971) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((825308244805 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1924819872581 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G027082F02LogDown + (1 : Rat)) = N3.frac (1924819872581) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-274203382971 : Int) * 1099511627776 * (1924819872581 : Int) = (-274203382971 : Int) * 1099511627776 * (1924819872581 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G027082F02LogDown - (1 : Rat)) / (q11EdgeS001G027082F02LogDown + (1 : Rat))) = N3.frac (-274203382971) (1924819872581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G027082F02LogDown = ((q11EdgeS001G027082F02LogDown - (1 : Rat)) / (q11EdgeS001G027082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G027082F02LogDown = N3.frac (-274203382971) (1924819872581) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G027082F02LogY = N3.frac (-274203382971) (1924819872581) := rfl
  have hInt23 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-274203382971 : Int) * 1924819872581 = (-274203382971 : Int) * 1924819872581 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G027082F02LogDown = q11EdgeS001G027082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G027082F02LogH0 : Rat := ((38656954110120339444602488963867382690923541880399404597111786252771798735202323765041547115983943366942236685425030662905076 : Rat) / 38394023636448472006662639879995282960971126081370475644459370861557182892645436313646422280274346434443394605116089989709055)
def q11EdgeS001G027082F02LogH1 : Rat := ((10490992133384939057695841771797167575563733529278385736598125886186105176410143561895487455373317943 : Rat) / 31088852683851016700348129890801209750101918975674997900432921469327150229903648699267189141499253765)
def q11EdgeS001G027082F02LogH2 : Rat := ((567653075694680522880403952581454748054138150978520789466559159302623933856 : Rat) / 2797069467402590434227224910115420981082949710163869893348612681471958681455)
def q11EdgeS001G027082F02LogH3 : Rat := ((153414541395767648835857877703349951384969868999751 : Rat) / 1056941865212894857303174339588670047579271974027517)
def q11EdgeS001G027082F02LogH4 : Rat := ((41430934417804775866698740 : Rat) / 366788222646390970484554539)
def q11EdgeS001G027082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082F02LogP1 : Rat := ((75187495232740892786841 : Rat) / 3704931541882737075601561)
def q11EdgeS001G027082F02LogP2 : Rat := ((5653159439373434479580610681805817023462759281 : Rat) / 13726517730037595549391874540112598020510025636721)
def q11EdgeS001G027082F02LogP3 : Rat := ((425046898397814283052425456052401133758422410438669491399679627421321 : Rat) / 50855808498228916985949543820280381474235449275706725333611139663126521481)
def q11EdgeS001G027082F02LogP4 : Rat := ((31958211646976964027317817385009201678851853071219314997162851561863341863576227078151636961 : Rat) / 188417288993036464850594726610916422727890418034393926669290433147437274120628173934952661463631841)
def q11EdgeS001G027082F02LogP5 : Rat := ((2402857885854004958507377179735154964081593084514939968090600738473278780505210908775177988688750482963221390030201 : Rat) / 698073157026335854666593452363550599290384110570372284444715833846494234411735205702662223277715389717152629183928908903801)
def q11EdgeS001G027082F02LogP6 : Rat := ((180664865837601858141311026743132134135017417212568628640075502283633788063347639877987297636611692711800315014924855810867969432045385041 : Rat) / 2586313258008532532802831117415733041483039425686764384202541131570612017525373365361426737994241362551052430073185441667429154505537209491154433361)
theorem q11EdgeS001G027082F02LogH6_exact : hsum (q11EdgeS001G027082F02LogY ^ 2) 6 0 = q11EdgeS001G027082F02LogH6 := by
  have hBridge1 : q11EdgeS001G027082F02LogY = N3.frac (-274203382971) (1924819872581) := rfl
  have hInt2 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274203382971 : Int) * (-274203382971 : Int) * (3704931541882737075601561 : Int) = (75187495232740892786841 : Int) * 1924819872581 * 1924819872581 := rfl
  have hBridge6 : (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) = N3.frac (75187495232740892786841) (3704931541882737075601561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F02LogY ^ 2) = (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) := pow_two q11EdgeS001G027082F02LogY
  have hBridge8 : (q11EdgeS001G027082F02LogY ^ 2) = N3.frac (75187495232740892786841) (3704931541882737075601561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G027082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G027082F02LogH5_exact : hsum (q11EdgeS001G027082F02LogY ^ 2) 5 1 = q11EdgeS001G027082F02LogH5 := by
  have hBridge1 : q11EdgeS001G027082F02LogY = N3.frac (-274203382971) (1924819872581) := rfl
  have hInt2 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274203382971 : Int) * (-274203382971 : Int) * (3704931541882737075601561 : Int) = (75187495232740892786841 : Int) * 1924819872581 * 1924819872581 := rfl
  have hBridge6 : (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) = N3.frac (75187495232740892786841) (3704931541882737075601561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F02LogY ^ 2) = (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) := pow_two q11EdgeS001G027082F02LogY
  have hBridge8 : (q11EdgeS001G027082F02LogY ^ 2) = N3.frac (75187495232740892786841) (3704931541882737075601561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75187495232740892786841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3704931541882737075601561 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G027082F02LogY ^ 2) * q11EdgeS001G027082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082F02LogY ^ 2) * q11EdgeS001G027082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082F02LogY ^ 2) * q11EdgeS001G027082F02LogH6)) = q11EdgeS001G027082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F02LogY ^ 2) 5 0 q11EdgeS001G027082F02LogH6 q11EdgeS001G027082F02LogH5 q11EdgeS001G027082F02LogH6_exact hBridge32
theorem q11EdgeS001G027082F02LogH4_exact : hsum (q11EdgeS001G027082F02LogY ^ 2) 4 2 = q11EdgeS001G027082F02LogH4 := by
  have hBridge1 : q11EdgeS001G027082F02LogY = N3.frac (-274203382971) (1924819872581) := rfl
  have hInt2 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274203382971 : Int) * (-274203382971 : Int) * (3704931541882737075601561 : Int) = (75187495232740892786841 : Int) * 1924819872581 * 1924819872581 := rfl
  have hBridge6 : (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) = N3.frac (75187495232740892786841) (3704931541882737075601561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F02LogY ^ 2) = (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) := pow_two q11EdgeS001G027082F02LogY
  have hBridge8 : (q11EdgeS001G027082F02LogY ^ 2) = N3.frac (75187495232740892786841) (3704931541882737075601561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F02LogH4 = N3.frac (41430934417804775866698740) (366788222646390970484554539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40754246960710107831617171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75187495232740892786841 : Int) * (1 : Int) * (40754246960710107831617171 : Int) = (75187495232740892786841 : Int) * 3704931541882737075601561 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G027082F02LogY ^ 2) * q11EdgeS001G027082F02LogH5) = N3.frac (75187495232740892786841) (40754246960710107831617171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40754246960710107831617171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (366788222646390970484554539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40754246960710107831617171 + (75187495232740892786841 : Int) * 9) * (366788222646390970484554539 : Int) = (41430934417804775866698740 : Int) * 9 * 40754246960710107831617171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082F02LogY ^ 2) * q11EdgeS001G027082F02LogH5)) = N3.frac (41430934417804775866698740) (366788222646390970484554539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (366788222646390970484554539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366788222646390970484554539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41430934417804775866698740 : Int) * 366788222646390970484554539 = (41430934417804775866698740 : Int) * 366788222646390970484554539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082F02LogY ^ 2) * q11EdgeS001G027082F02LogH5)) = q11EdgeS001G027082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F02LogY ^ 2) 4 1 q11EdgeS001G027082F02LogH5 q11EdgeS001G027082F02LogH4 q11EdgeS001G027082F02LogH5_exact hBridge32
theorem q11EdgeS001G027082F02LogH3_exact : hsum (q11EdgeS001G027082F02LogY ^ 2) 3 3 = q11EdgeS001G027082F02LogH3 := by
  have hBridge1 : q11EdgeS001G027082F02LogY = N3.frac (-274203382971) (1924819872581) := rfl
  have hInt2 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274203382971 : Int) * (-274203382971 : Int) * (3704931541882737075601561 : Int) = (75187495232740892786841 : Int) * 1924819872581 * 1924819872581 := rfl
  have hBridge6 : (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) = N3.frac (75187495232740892786841) (3704931541882737075601561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F02LogY ^ 2) = (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) := pow_two q11EdgeS001G027082F02LogY
  have hBridge8 : (q11EdgeS001G027082F02LogY ^ 2) = N3.frac (75187495232740892786841) (3704931541882737075601561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F02LogH3 = N3.frac (153414541395767648835857877703349951384969868999751) (1056941865212894857303174339588670047579271974027517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F02LogH4 = N3.frac (41430934417804775866698740) (366788222646390970484554539) := rfl
  have hInt19 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (366788222646390970484554539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (150991695030413551043310619941238578225610282003931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75187495232740892786841 : Int) * (41430934417804775866698740 : Int) * (150991695030413551043310619941238578225610282003931 : Int) = (346120909336299684649608251730196165622798142260 : Int) * 3704931541882737075601561 * 366788222646390970484554539 := rfl
  have hBridge23 : ((q11EdgeS001G027082F02LogY ^ 2) * q11EdgeS001G027082F02LogH4) = N3.frac (346120909336299684649608251730196165622798142260) (150991695030413551043310619941238578225610282003931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (150991695030413551043310619941238578225610282003931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1056941865212894857303174339588670047579271974027517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 150991695030413551043310619941238578225610282003931 + (346120909336299684649608251730196165622798142260 : Int) * 7) * (1056941865212894857303174339588670047579271974027517 : Int) = (153414541395767648835857877703349951384969868999751 : Int) * 7 * 150991695030413551043310619941238578225610282003931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082F02LogY ^ 2) * q11EdgeS001G027082F02LogH4)) = N3.frac (153414541395767648835857877703349951384969868999751) (1056941865212894857303174339588670047579271974027517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1056941865212894857303174339588670047579271974027517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1056941865212894857303174339588670047579271974027517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153414541395767648835857877703349951384969868999751 : Int) * 1056941865212894857303174339588670047579271974027517 = (153414541395767648835857877703349951384969868999751 : Int) * 1056941865212894857303174339588670047579271974027517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082F02LogY ^ 2) * q11EdgeS001G027082F02LogH4)) = q11EdgeS001G027082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F02LogY ^ 2) 3 2 q11EdgeS001G027082F02LogH4 q11EdgeS001G027082F02LogH3 q11EdgeS001G027082F02LogH4_exact hBridge32
theorem q11EdgeS001G027082F02LogH2_exact : hsum (q11EdgeS001G027082F02LogY ^ 2) 2 4 = q11EdgeS001G027082F02LogH2 := by
  have hBridge1 : q11EdgeS001G027082F02LogY = N3.frac (-274203382971) (1924819872581) := rfl
  have hInt2 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274203382971 : Int) * (-274203382971 : Int) * (3704931541882737075601561 : Int) = (75187495232740892786841 : Int) * 1924819872581 * 1924819872581 := rfl
  have hBridge6 : (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) = N3.frac (75187495232740892786841) (3704931541882737075601561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F02LogY ^ 2) = (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) := pow_two q11EdgeS001G027082F02LogY
  have hBridge8 : (q11EdgeS001G027082F02LogY ^ 2) = N3.frac (75187495232740892786841) (3704931541882737075601561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F02LogH2 = N3.frac (567653075694680522880403952581454748054138150978520789466559159302623933856) (2797069467402590434227224910115420981082949710163869893348612681471958681455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F02LogH3 = N3.frac (153414541395767648835857877703349951384969868999751) (1056941865212894857303174339588670047579271974027517) := rfl
  have hInt19 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1056941865212894857303174339588670047579271974027517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (559413893480518086845444982023084196216589942032773978669722536294391736291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75187495232740892786841 : Int) * (153414541395767648835857877703349951384969868999751 : Int) * (559413893480518086845444982023084196216589942032773978669722536294391736291 : Int) = (1647836442832487206991794111674110367509641789149362159367324601646439513 : Int) * 3704931541882737075601561 * 1056941865212894857303174339588670047579271974027517 := rfl
  have hBridge23 : ((q11EdgeS001G027082F02LogY ^ 2) * q11EdgeS001G027082F02LogH3) = N3.frac (1647836442832487206991794111674110367509641789149362159367324601646439513) (559413893480518086845444982023084196216589942032773978669722536294391736291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (559413893480518086845444982023084196216589942032773978669722536294391736291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2797069467402590434227224910115420981082949710163869893348612681471958681455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 559413893480518086845444982023084196216589942032773978669722536294391736291 + (1647836442832487206991794111674110367509641789149362159367324601646439513 : Int) * 5) * (2797069467402590434227224910115420981082949710163869893348612681471958681455 : Int) = (567653075694680522880403952581454748054138150978520789466559159302623933856 : Int) * 5 * 559413893480518086845444982023084196216589942032773978669722536294391736291 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082F02LogY ^ 2) * q11EdgeS001G027082F02LogH3)) = N3.frac (567653075694680522880403952581454748054138150978520789466559159302623933856) (2797069467402590434227224910115420981082949710163869893348612681471958681455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2797069467402590434227224910115420981082949710163869893348612681471958681455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2797069467402590434227224910115420981082949710163869893348612681471958681455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (567653075694680522880403952581454748054138150978520789466559159302623933856 : Int) * 2797069467402590434227224910115420981082949710163869893348612681471958681455 = (567653075694680522880403952581454748054138150978520789466559159302623933856 : Int) * 2797069467402590434227224910115420981082949710163869893348612681471958681455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082F02LogY ^ 2) * q11EdgeS001G027082F02LogH3)) = q11EdgeS001G027082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F02LogY ^ 2) 2 3 q11EdgeS001G027082F02LogH3 q11EdgeS001G027082F02LogH2 q11EdgeS001G027082F02LogH3_exact hBridge32
theorem q11EdgeS001G027082F02LogH1_exact : hsum (q11EdgeS001G027082F02LogY ^ 2) 1 5 = q11EdgeS001G027082F02LogH1 := by
  have hBridge1 : q11EdgeS001G027082F02LogY = N3.frac (-274203382971) (1924819872581) := rfl
  have hInt2 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274203382971 : Int) * (-274203382971 : Int) * (3704931541882737075601561 : Int) = (75187495232740892786841 : Int) * 1924819872581 * 1924819872581 := rfl
  have hBridge6 : (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) = N3.frac (75187495232740892786841) (3704931541882737075601561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F02LogY ^ 2) = (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) := pow_two q11EdgeS001G027082F02LogY
  have hBridge8 : (q11EdgeS001G027082F02LogY ^ 2) = N3.frac (75187495232740892786841) (3704931541882737075601561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F02LogH1 = N3.frac (10490992133384939057695841771797167575563733529278385736598125886186105176410143561895487455373317943) (31088852683851016700348129890801209750101918975674997900432921469327150229903648699267189141499253765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F02LogH2 = N3.frac (567653075694680522880403952581454748054138150978520789466559159302623933856) (2797069467402590434227224910115420981082949710163869893348612681471958681455) := rfl
  have hInt19 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2797069467402590434227224910115420981082949710163869893348612681471958681455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10362950894617005566782709963600403250033972991891665966810973823109050076634549566422396380499751255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75187495232740892786841 : Int) * (567653075694680522880403952581454748054138150978520789466559159302623933856 : Int) * (10362950894617005566782709963600403250033972991891665966810973823109050076634549566422396380499751255 : Int) = (42680412922644496971043936065588108509920179128906589929050687692351699925197998491030358291188896 : Int) * 3704931541882737075601561 * 2797069467402590434227224910115420981082949710163869893348612681471958681455 := rfl
  have hBridge23 : ((q11EdgeS001G027082F02LogY ^ 2) * q11EdgeS001G027082F02LogH2) = N3.frac (42680412922644496971043936065588108509920179128906589929050687692351699925197998491030358291188896) (10362950894617005566782709963600403250033972991891665966810973823109050076634549566422396380499751255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10362950894617005566782709963600403250033972991891665966810973823109050076634549566422396380499751255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31088852683851016700348129890801209750101918975674997900432921469327150229903648699267189141499253765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10362950894617005566782709963600403250033972991891665966810973823109050076634549566422396380499751255 + (42680412922644496971043936065588108509920179128906589929050687692351699925197998491030358291188896 : Int) * 3) * (31088852683851016700348129890801209750101918975674997900432921469327150229903648699267189141499253765 : Int) = (10490992133384939057695841771797167575563733529278385736598125886186105176410143561895487455373317943 : Int) * 3 * 10362950894617005566782709963600403250033972991891665966810973823109050076634549566422396380499751255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082F02LogY ^ 2) * q11EdgeS001G027082F02LogH2)) = N3.frac (10490992133384939057695841771797167575563733529278385736598125886186105176410143561895487455373317943) (31088852683851016700348129890801209750101918975674997900432921469327150229903648699267189141499253765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31088852683851016700348129890801209750101918975674997900432921469327150229903648699267189141499253765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31088852683851016700348129890801209750101918975674997900432921469327150229903648699267189141499253765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10490992133384939057695841771797167575563733529278385736598125886186105176410143561895487455373317943 : Int) * 31088852683851016700348129890801209750101918975674997900432921469327150229903648699267189141499253765 = (10490992133384939057695841771797167575563733529278385736598125886186105176410143561895487455373317943 : Int) * 31088852683851016700348129890801209750101918975674997900432921469327150229903648699267189141499253765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082F02LogY ^ 2) * q11EdgeS001G027082F02LogH2)) = q11EdgeS001G027082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F02LogY ^ 2) 1 4 q11EdgeS001G027082F02LogH2 q11EdgeS001G027082F02LogH1 q11EdgeS001G027082F02LogH2_exact hBridge32
theorem q11EdgeS001G027082F02LogH0_exact : hsum (q11EdgeS001G027082F02LogY ^ 2) 0 6 = q11EdgeS001G027082F02LogH0 := by
  have hBridge1 : q11EdgeS001G027082F02LogY = N3.frac (-274203382971) (1924819872581) := rfl
  have hInt2 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274203382971 : Int) * (-274203382971 : Int) * (3704931541882737075601561 : Int) = (75187495232740892786841 : Int) * 1924819872581 * 1924819872581 := rfl
  have hBridge6 : (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) = N3.frac (75187495232740892786841) (3704931541882737075601561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F02LogY ^ 2) = (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) := pow_two q11EdgeS001G027082F02LogY
  have hBridge8 : (q11EdgeS001G027082F02LogY ^ 2) = N3.frac (75187495232740892786841) (3704931541882737075601561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F02LogH0 = N3.frac (38656954110120339444602488963867382690923541880399404597111786252771798735202323765041547115983943366942236685425030662905076) (38394023636448472006662639879995282960971126081370475644459370861557182892645436313646422280274346434443394605116089989709055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F02LogH1 = N3.frac (10490992133384939057695841771797167575563733529278385736598125886186105176410143561895487455373317943) (31088852683851016700348129890801209750101918975674997900432921469327150229903648699267189141499253765) := rfl
  have hInt19 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31088852683851016700348129890801209750101918975674997900432921469327150229903648699267189141499253765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38394023636448472006662639879995282960971126081370475644459370861557182892645436313646422280274346434443394605116089989709055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75187495232740892786841 : Int) * (10490992133384939057695841771797167575563733529278385736598125886186105176410143561895487455373317943 : Int) * (38394023636448472006662639879995282960971126081370475644459370861557182892645436313646422280274346434443394605116089989709055 : Int) = (262930473671867437939849083872099729952415799028928952652415391214615842556887451395124835709596932498842080308940673196021 : Int) * 3704931541882737075601561 * 31088852683851016700348129890801209750101918975674997900432921469327150229903648699267189141499253765 := rfl
  have hBridge23 : ((q11EdgeS001G027082F02LogY ^ 2) * q11EdgeS001G027082F02LogH1) = N3.frac (262930473671867437939849083872099729952415799028928952652415391214615842556887451395124835709596932498842080308940673196021) (38394023636448472006662639879995282960971126081370475644459370861557182892645436313646422280274346434443394605116089989709055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38394023636448472006662639879995282960971126081370475644459370861557182892645436313646422280274346434443394605116089989709055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38394023636448472006662639879995282960971126081370475644459370861557182892645436313646422280274346434443394605116089989709055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38394023636448472006662639879995282960971126081370475644459370861557182892645436313646422280274346434443394605116089989709055 + (262930473671867437939849083872099729952415799028928952652415391214615842556887451395124835709596932498842080308940673196021 : Int) * 1) * (38394023636448472006662639879995282960971126081370475644459370861557182892645436313646422280274346434443394605116089989709055 : Int) = (38656954110120339444602488963867382690923541880399404597111786252771798735202323765041547115983943366942236685425030662905076 : Int) * 1 * 38394023636448472006662639879995282960971126081370475644459370861557182892645436313646422280274346434443394605116089989709055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082F02LogY ^ 2) * q11EdgeS001G027082F02LogH1)) = N3.frac (38656954110120339444602488963867382690923541880399404597111786252771798735202323765041547115983943366942236685425030662905076) (38394023636448472006662639879995282960971126081370475644459370861557182892645436313646422280274346434443394605116089989709055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38394023636448472006662639879995282960971126081370475644459370861557182892645436313646422280274346434443394605116089989709055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38394023636448472006662639879995282960971126081370475644459370861557182892645436313646422280274346434443394605116089989709055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38656954110120339444602488963867382690923541880399404597111786252771798735202323765041547115983943366942236685425030662905076 : Int) * 38394023636448472006662639879995282960971126081370475644459370861557182892645436313646422280274346434443394605116089989709055 = (38656954110120339444602488963867382690923541880399404597111786252771798735202323765041547115983943366942236685425030662905076 : Int) * 38394023636448472006662639879995282960971126081370475644459370861557182892645436313646422280274346434443394605116089989709055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082F02LogY ^ 2) * q11EdgeS001G027082F02LogH1)) = q11EdgeS001G027082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F02LogY ^ 2) 0 5 q11EdgeS001G027082F02LogH1 q11EdgeS001G027082F02LogH0 q11EdgeS001G027082F02LogH1_exact hBridge32
theorem q11EdgeS001G027082F02LogP0_exact : (q11EdgeS001G027082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G027082F02LogP0 := by
  have hBridge1 : q11EdgeS001G027082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G027082F02LogP1_exact : (q11EdgeS001G027082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G027082F02LogP1 := by
  have hBridge1 : q11EdgeS001G027082F02LogP1 = N3.frac (75187495232740892786841) (3704931541882737075601561) := rfl
  have hBridge2 : q11EdgeS001G027082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082F02LogY = N3.frac (-274203382971) (1924819872581) := rfl
  have hInt4 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274203382971 : Int) * (-274203382971 : Int) * (3704931541882737075601561 : Int) = (75187495232740892786841 : Int) * 1924819872581 * 1924819872581 := rfl
  have hBridge8 : (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) = N3.frac (75187495232740892786841) (3704931541882737075601561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F02LogY ^ 2) = (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) := pow_two q11EdgeS001G027082F02LogY
  have hBridge10 : (q11EdgeS001G027082F02LogY ^ 2) = N3.frac (75187495232740892786841) (3704931541882737075601561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (75187495232740892786841 : Int) * (3704931541882737075601561 : Int) = (75187495232740892786841 : Int) * 1 * 3704931541882737075601561 := rfl
  have hBridge15 : (q11EdgeS001G027082F02LogP0 * (q11EdgeS001G027082F02LogY ^ 2)) = N3.frac (75187495232740892786841) (3704931541882737075601561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75187495232740892786841 : Int) * 3704931541882737075601561 = (75187495232740892786841 : Int) * 3704931541882737075601561 := rfl
  have hBridge19 : (q11EdgeS001G027082F02LogP0 * (q11EdgeS001G027082F02LogY ^ 2)) = q11EdgeS001G027082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F02LogY ^ 2) 0 q11EdgeS001G027082F02LogP0 q11EdgeS001G027082F02LogP1 q11EdgeS001G027082F02LogP0_exact hBridge19
theorem q11EdgeS001G027082F02LogP2_exact : (q11EdgeS001G027082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G027082F02LogP2 := by
  have hBridge1 : q11EdgeS001G027082F02LogP2 = N3.frac (5653159439373434479580610681805817023462759281) (13726517730037595549391874540112598020510025636721) := rfl
  have hBridge2 : q11EdgeS001G027082F02LogP1 = N3.frac (75187495232740892786841) (3704931541882737075601561) := rfl
  have hBridge3 : q11EdgeS001G027082F02LogY = N3.frac (-274203382971) (1924819872581) := rfl
  have hInt4 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274203382971 : Int) * (-274203382971 : Int) * (3704931541882737075601561 : Int) = (75187495232740892786841 : Int) * 1924819872581 * 1924819872581 := rfl
  have hBridge8 : (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) = N3.frac (75187495232740892786841) (3704931541882737075601561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F02LogY ^ 2) = (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) := pow_two q11EdgeS001G027082F02LogY
  have hBridge10 : (q11EdgeS001G027082F02LogY ^ 2) = N3.frac (75187495232740892786841) (3704931541882737075601561) := hBridge9.trans hBridge8
  have hInt11 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13726517730037595549391874540112598020510025636721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75187495232740892786841 : Int) * (75187495232740892786841 : Int) * (13726517730037595549391874540112598020510025636721 : Int) = (5653159439373434479580610681805817023462759281 : Int) * 3704931541882737075601561 * 3704931541882737075601561 := rfl
  have hBridge15 : (q11EdgeS001G027082F02LogP1 * (q11EdgeS001G027082F02LogY ^ 2)) = N3.frac (5653159439373434479580610681805817023462759281) (13726517730037595549391874540112598020510025636721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13726517730037595549391874540112598020510025636721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13726517730037595549391874540112598020510025636721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5653159439373434479580610681805817023462759281 : Int) * 13726517730037595549391874540112598020510025636721 = (5653159439373434479580610681805817023462759281 : Int) * 13726517730037595549391874540112598020510025636721 := rfl
  have hBridge19 : (q11EdgeS001G027082F02LogP1 * (q11EdgeS001G027082F02LogY ^ 2)) = q11EdgeS001G027082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F02LogY ^ 2) 1 q11EdgeS001G027082F02LogP1 q11EdgeS001G027082F02LogP2 q11EdgeS001G027082F02LogP1_exact hBridge19
theorem q11EdgeS001G027082F02LogP3_exact : (q11EdgeS001G027082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G027082F02LogP3 := by
  have hBridge1 : q11EdgeS001G027082F02LogP3 = N3.frac (425046898397814283052425456052401133758422410438669491399679627421321) (50855808498228916985949543820280381474235449275706725333611139663126521481) := rfl
  have hBridge2 : q11EdgeS001G027082F02LogP2 = N3.frac (5653159439373434479580610681805817023462759281) (13726517730037595549391874540112598020510025636721) := rfl
  have hBridge3 : q11EdgeS001G027082F02LogY = N3.frac (-274203382971) (1924819872581) := rfl
  have hInt4 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274203382971 : Int) * (-274203382971 : Int) * (3704931541882737075601561 : Int) = (75187495232740892786841 : Int) * 1924819872581 * 1924819872581 := rfl
  have hBridge8 : (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) = N3.frac (75187495232740892786841) (3704931541882737075601561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F02LogY ^ 2) = (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) := pow_two q11EdgeS001G027082F02LogY
  have hBridge10 : (q11EdgeS001G027082F02LogY ^ 2) = N3.frac (75187495232740892786841) (3704931541882737075601561) := hBridge9.trans hBridge8
  have hInt11 : (13726517730037595549391874540112598020510025636721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50855808498228916985949543820280381474235449275706725333611139663126521481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5653159439373434479580610681805817023462759281 : Int) * (75187495232740892786841 : Int) * (50855808498228916985949543820280381474235449275706725333611139663126521481 : Int) = (425046898397814283052425456052401133758422410438669491399679627421321 : Int) * 13726517730037595549391874540112598020510025636721 * 3704931541882737075601561 := rfl
  have hBridge15 : (q11EdgeS001G027082F02LogP2 * (q11EdgeS001G027082F02LogY ^ 2)) = N3.frac (425046898397814283052425456052401133758422410438669491399679627421321) (50855808498228916985949543820280381474235449275706725333611139663126521481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50855808498228916985949543820280381474235449275706725333611139663126521481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50855808498228916985949543820280381474235449275706725333611139663126521481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (425046898397814283052425456052401133758422410438669491399679627421321 : Int) * 50855808498228916985949543820280381474235449275706725333611139663126521481 = (425046898397814283052425456052401133758422410438669491399679627421321 : Int) * 50855808498228916985949543820280381474235449275706725333611139663126521481 := rfl
  have hBridge19 : (q11EdgeS001G027082F02LogP2 * (q11EdgeS001G027082F02LogY ^ 2)) = q11EdgeS001G027082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F02LogY ^ 2) 2 q11EdgeS001G027082F02LogP2 q11EdgeS001G027082F02LogP3 q11EdgeS001G027082F02LogP2_exact hBridge19
theorem q11EdgeS001G027082F02LogP4_exact : (q11EdgeS001G027082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G027082F02LogP4 := by
  have hBridge1 : q11EdgeS001G027082F02LogP4 = N3.frac (31958211646976964027317817385009201678851853071219314997162851561863341863576227078151636961) (188417288993036464850594726610916422727890418034393926669290433147437274120628173934952661463631841) := rfl
  have hBridge2 : q11EdgeS001G027082F02LogP3 = N3.frac (425046898397814283052425456052401133758422410438669491399679627421321) (50855808498228916985949543820280381474235449275706725333611139663126521481) := rfl
  have hBridge3 : q11EdgeS001G027082F02LogY = N3.frac (-274203382971) (1924819872581) := rfl
  have hInt4 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274203382971 : Int) * (-274203382971 : Int) * (3704931541882737075601561 : Int) = (75187495232740892786841 : Int) * 1924819872581 * 1924819872581 := rfl
  have hBridge8 : (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) = N3.frac (75187495232740892786841) (3704931541882737075601561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F02LogY ^ 2) = (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) := pow_two q11EdgeS001G027082F02LogY
  have hBridge10 : (q11EdgeS001G027082F02LogY ^ 2) = N3.frac (75187495232740892786841) (3704931541882737075601561) := hBridge9.trans hBridge8
  have hInt11 : (50855808498228916985949543820280381474235449275706725333611139663126521481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (188417288993036464850594726610916422727890418034393926669290433147437274120628173934952661463631841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (425046898397814283052425456052401133758422410438669491399679627421321 : Int) * (75187495232740892786841 : Int) * (188417288993036464850594726610916422727890418034393926669290433147437274120628173934952661463631841 : Int) = (31958211646976964027317817385009201678851853071219314997162851561863341863576227078151636961 : Int) * 50855808498228916985949543820280381474235449275706725333611139663126521481 * 3704931541882737075601561 := rfl
  have hBridge15 : (q11EdgeS001G027082F02LogP3 * (q11EdgeS001G027082F02LogY ^ 2)) = N3.frac (31958211646976964027317817385009201678851853071219314997162851561863341863576227078151636961) (188417288993036464850594726610916422727890418034393926669290433147437274120628173934952661463631841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (188417288993036464850594726610916422727890418034393926669290433147437274120628173934952661463631841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (188417288993036464850594726610916422727890418034393926669290433147437274120628173934952661463631841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31958211646976964027317817385009201678851853071219314997162851561863341863576227078151636961 : Int) * 188417288993036464850594726610916422727890418034393926669290433147437274120628173934952661463631841 = (31958211646976964027317817385009201678851853071219314997162851561863341863576227078151636961 : Int) * 188417288993036464850594726610916422727890418034393926669290433147437274120628173934952661463631841 := rfl
  have hBridge19 : (q11EdgeS001G027082F02LogP3 * (q11EdgeS001G027082F02LogY ^ 2)) = q11EdgeS001G027082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F02LogY ^ 2) 3 q11EdgeS001G027082F02LogP3 q11EdgeS001G027082F02LogP4 q11EdgeS001G027082F02LogP3_exact hBridge19
theorem q11EdgeS001G027082F02LogP5_exact : (q11EdgeS001G027082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G027082F02LogP5 := by
  have hBridge1 : q11EdgeS001G027082F02LogP5 = N3.frac (2402857885854004958507377179735154964081593084514939968090600738473278780505210908775177988688750482963221390030201) (698073157026335854666593452363550599290384110570372284444715833846494234411735205702662223277715389717152629183928908903801) := rfl
  have hBridge2 : q11EdgeS001G027082F02LogP4 = N3.frac (31958211646976964027317817385009201678851853071219314997162851561863341863576227078151636961) (188417288993036464850594726610916422727890418034393926669290433147437274120628173934952661463631841) := rfl
  have hBridge3 : q11EdgeS001G027082F02LogY = N3.frac (-274203382971) (1924819872581) := rfl
  have hInt4 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274203382971 : Int) * (-274203382971 : Int) * (3704931541882737075601561 : Int) = (75187495232740892786841 : Int) * 1924819872581 * 1924819872581 := rfl
  have hBridge8 : (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) = N3.frac (75187495232740892786841) (3704931541882737075601561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F02LogY ^ 2) = (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) := pow_two q11EdgeS001G027082F02LogY
  have hBridge10 : (q11EdgeS001G027082F02LogY ^ 2) = N3.frac (75187495232740892786841) (3704931541882737075601561) := hBridge9.trans hBridge8
  have hInt11 : (188417288993036464850594726610916422727890418034393926669290433147437274120628173934952661463631841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (698073157026335854666593452363550599290384110570372284444715833846494234411735205702662223277715389717152629183928908903801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31958211646976964027317817385009201678851853071219314997162851561863341863576227078151636961 : Int) * (75187495232740892786841 : Int) * (698073157026335854666593452363550599290384110570372284444715833846494234411735205702662223277715389717152629183928908903801 : Int) = (2402857885854004958507377179735154964081593084514939968090600738473278780505210908775177988688750482963221390030201 : Int) * 188417288993036464850594726610916422727890418034393926669290433147437274120628173934952661463631841 * 3704931541882737075601561 := rfl
  have hBridge15 : (q11EdgeS001G027082F02LogP4 * (q11EdgeS001G027082F02LogY ^ 2)) = N3.frac (2402857885854004958507377179735154964081593084514939968090600738473278780505210908775177988688750482963221390030201) (698073157026335854666593452363550599290384110570372284444715833846494234411735205702662223277715389717152629183928908903801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (698073157026335854666593452363550599290384110570372284444715833846494234411735205702662223277715389717152629183928908903801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (698073157026335854666593452363550599290384110570372284444715833846494234411735205702662223277715389717152629183928908903801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2402857885854004958507377179735154964081593084514939968090600738473278780505210908775177988688750482963221390030201 : Int) * 698073157026335854666593452363550599290384110570372284444715833846494234411735205702662223277715389717152629183928908903801 = (2402857885854004958507377179735154964081593084514939968090600738473278780505210908775177988688750482963221390030201 : Int) * 698073157026335854666593452363550599290384110570372284444715833846494234411735205702662223277715389717152629183928908903801 := rfl
  have hBridge19 : (q11EdgeS001G027082F02LogP4 * (q11EdgeS001G027082F02LogY ^ 2)) = q11EdgeS001G027082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F02LogY ^ 2) 4 q11EdgeS001G027082F02LogP4 q11EdgeS001G027082F02LogP5 q11EdgeS001G027082F02LogP4_exact hBridge19
theorem q11EdgeS001G027082F02LogP6_exact : (q11EdgeS001G027082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G027082F02LogP6 := by
  have hBridge1 : q11EdgeS001G027082F02LogP6 = N3.frac (180664865837601858141311026743132134135017417212568628640075502283633788063347639877987297636611692711800315014924855810867969432045385041) (2586313258008532532802831117415733041483039425686764384202541131570612017525373365361426737994241362551052430073185441667429154505537209491154433361) := rfl
  have hBridge2 : q11EdgeS001G027082F02LogP5 = N3.frac (2402857885854004958507377179735154964081593084514939968090600738473278780505210908775177988688750482963221390030201) (698073157026335854666593452363550599290384110570372284444715833846494234411735205702662223277715389717152629183928908903801) := rfl
  have hBridge3 : q11EdgeS001G027082F02LogY = N3.frac (-274203382971) (1924819872581) := rfl
  have hInt4 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274203382971 : Int) * (-274203382971 : Int) * (3704931541882737075601561 : Int) = (75187495232740892786841 : Int) * 1924819872581 * 1924819872581 := rfl
  have hBridge8 : (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) = N3.frac (75187495232740892786841) (3704931541882737075601561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F02LogY ^ 2) = (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) := pow_two q11EdgeS001G027082F02LogY
  have hBridge10 : (q11EdgeS001G027082F02LogY ^ 2) = N3.frac (75187495232740892786841) (3704931541882737075601561) := hBridge9.trans hBridge8
  have hInt11 : (698073157026335854666593452363550599290384110570372284444715833846494234411735205702662223277715389717152629183928908903801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2586313258008532532802831117415733041483039425686764384202541131570612017525373365361426737994241362551052430073185441667429154505537209491154433361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2402857885854004958507377179735154964081593084514939968090600738473278780505210908775177988688750482963221390030201 : Int) * (75187495232740892786841 : Int) * (2586313258008532532802831117415733041483039425686764384202541131570612017525373365361426737994241362551052430073185441667429154505537209491154433361 : Int) = (180664865837601858141311026743132134135017417212568628640075502283633788063347639877987297636611692711800315014924855810867969432045385041 : Int) * 698073157026335854666593452363550599290384110570372284444715833846494234411735205702662223277715389717152629183928908903801 * 3704931541882737075601561 := rfl
  have hBridge15 : (q11EdgeS001G027082F02LogP5 * (q11EdgeS001G027082F02LogY ^ 2)) = N3.frac (180664865837601858141311026743132134135017417212568628640075502283633788063347639877987297636611692711800315014924855810867969432045385041) (2586313258008532532802831117415733041483039425686764384202541131570612017525373365361426737994241362551052430073185441667429154505537209491154433361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2586313258008532532802831117415733041483039425686764384202541131570612017525373365361426737994241362551052430073185441667429154505537209491154433361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2586313258008532532802831117415733041483039425686764384202541131570612017525373365361426737994241362551052430073185441667429154505537209491154433361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (180664865837601858141311026743132134135017417212568628640075502283633788063347639877987297636611692711800315014924855810867969432045385041 : Int) * 2586313258008532532802831117415733041483039425686764384202541131570612017525373365361426737994241362551052430073185441667429154505537209491154433361 = (180664865837601858141311026743132134135017417212568628640075502283633788063347639877987297636611692711800315014924855810867969432045385041 : Int) * 2586313258008532532802831117415733041483039425686764384202541131570612017525373365361426737994241362551052430073185441667429154505537209491154433361 := rfl
  have hBridge19 : (q11EdgeS001G027082F02LogP5 * (q11EdgeS001G027082F02LogY ^ 2)) = q11EdgeS001G027082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F02LogY ^ 2) 5 q11EdgeS001G027082F02LogP5 q11EdgeS001G027082F02LogP6 q11EdgeS001G027082F02LogP5_exact hBridge19
def q11EdgeS001G027082F02LogPositive : QI := ⟨((436900767227 : Rat) / 137438953472), ((3495206137863 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G027082F02LogPositive_exact : logPos q11EdgeS001G027082F02LogArgument q11EdgeS001G027082F02LogK = q11EdgeS001G027082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G027082F02LogArgument q11EdgeS001G027082F02LogK q11EdgeS001G027082F02LogDown q11EdgeS001G027082F02LogUp q11EdgeS001G027082F02LogY q11EdgeS001G027082F02LogH0 q11EdgeS001G027082F02LogP6 q11EdgeS001G027082F02LogPositive
    q11EdgeS001G027082F02LogDown_exact q11EdgeS001G027082F02LogUp_exact q11EdgeS001G027082F02LogY_exact q11EdgeS001G027082F02LogH0_exact q11EdgeS001G027082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F02LogDown = N3.frac (825308244805) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G027082F02LogUp = N3.frac (412654122403) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G027082F02LogY = N3.frac (-274203382971) (1924819872581) := rfl
  have hBridge7 : q11EdgeS001G027082F02LogH0 = N3.frac (38656954110120339444602488963867382690923541880399404597111786252771798735202323765041547115983943366942236685425030662905076) (38394023636448472006662639879995282960971126081370475644459370861557182892645436313646422280274346434443394605116089989709055) := rfl
  have hBridge8 : q11EdgeS001G027082F02LogP6 = N3.frac (180664865837601858141311026743132134135017417212568628640075502283633788063347639877987297636611692711800315014924855810867969432045385041) (2586313258008532532802831117415733041483039425686764384202541131570612017525373365361426737994241362551052430073185441667429154505537209491154433361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (825308244805 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 825308244804 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G027082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1924819872581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1924819872580 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-274203382971 : Int) * 1 < (0 : Int) * 1924819872581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274203382970 rfl
  have hBridge16 : q11EdgeS001G027082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G027082F02LogY) = N3.frac (274203382971) (1924819872581) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-274203382971) (1924819872581))
  have hInt18 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (38394023636448472006662639879995282960971126081370475644459370861557182892645436313646422280274346434443394605116089989709055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (73901579683780650155236527876865609679817483299963604767823650080373920966667101727244056885004186973668386473476655144704712846361920955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-274203382971 : Int) * (38656954110120339444602488963867382690923541880399404597111786252771798735202323765041547115983943366942236685425030662905076 : Int) * (73901579683780650155236527876865609679817483299963604767823650080373920966667101727244056885004186973668386473476655144704712846361920955 : Int) = (-10599867592349699943624853720219128917254724479910915417182221086366678538857216202514821965570485778532437307088925336769978557847860796 : Int) * 1924819872581 * 38394023636448472006662639879995282960971126081370475644459370861557182892645436313646422280274346434443394605116089989709055 := rfl
  have hBridge22 : (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogH0) = N3.frac (-10599867592349699943624853720219128917254724479910915417182221086366678538857216202514821965570485778532437307088925336769978557847860796) (73901579683780650155236527876865609679817483299963604767823650080373920966667101727244056885004186973668386473476655144704712846361920955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (73901579683780650155236527876865609679817483299963604767823650080373920966667101727244056885004186973668386473476655144704712846361920955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73901579683780650155236527876865609679817483299963604767823650080373920966667101727244056885004186973668386473476655144704712846361920955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10599867592349699943624853720219128917254724479910915417182221086366678538857216202514821965570485778532437307088925336769978557847860796 : Int) * (73901579683780650155236527876865609679817483299963604767823650080373920966667101727244056885004186973668386473476655144704712846361920955 : Int) = (-21199735184699399887249707440438257834509448959821830834364442172733357077714432405029643931140971557064874614177850673539957115695721592 : Int) * 1 * 73901579683780650155236527876865609679817483299963604767823650080373920966667101727244056885004186973668386473476655144704712846361920955 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogH0)) = N3.frac (-21199735184699399887249707440438257834509448959821830834364442172733357077714432405029643931140971557064874614177850673539957115695721592) (73901579683780650155236527876865609679817483299963604767823650080373920966667101727244056885004186973668386473476655144704712846361920955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2586313258008532532802831117415733041483039425686764384202541131570612017525373365361426737994241362551052430073185441667429154505537209491154433361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4978187155734534567600338594220213122912095534622997240418904150166156979977376500049432572838442130977276563560919214335085193353192693631718180268513275574741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (274203382971 : Int) * (180664865837601858141311026743132134135017417212568628640075502283633788063347639877987297636611692711800315014924855810867969432045385041 : Int) * (4978187155734534567600338594220213122912095534622997240418904150166156979977376500049432572838442130977276563560919214335085193353192693631718180268513275574741 : Int) = (49538917396672277000143121702072283420280722673693242993614901871034420653849561305772742686525199167470351308915881818694384566092262074250477536811 : Int) * 1924819872581 * 2586313258008532532802831117415733041483039425686764384202541131570612017525373365361426737994241362551052430073185441667429154505537209491154433361 := rfl
  have hBridge32 : ((-q11EdgeS001G027082F02LogY) * q11EdgeS001G027082F02LogP6) = N3.frac (49538917396672277000143121702072283420280722673693242993614901871034420653849561305772742686525199167470351308915881818694384566092262074250477536811) (4978187155734534567600338594220213122912095534622997240418904150166156979977376500049432572838442130977276563560919214335085193353192693631718180268513275574741) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1924819872581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-274203382971 : Int) * (-274203382971 : Int) * (3704931541882737075601561 : Int) = (75187495232740892786841 : Int) * 1924819872581 * 1924819872581 := rfl
  have hBridge37 : (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) = N3.frac (75187495232740892786841) (3704931541882737075601561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G027082F02LogY ^ 2) = (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogY) := pow_two q11EdgeS001G027082F02LogY
  have hBridge39 : (q11EdgeS001G027082F02LogY ^ 2) = N3.frac (75187495232740892786841) (3704931541882737075601561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3704931541882737075601561 - (75187495232740892786841 : Int) * 1) * (3704931541882737075601561 : Int) = (3629744046649996182814720 : Int) * 1 * 3704931541882737075601561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G027082F02LogY ^ 2)) = N3.frac (3629744046649996182814720) (3704931541882737075601561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4978187155734534567600338594220213122912095534622997240418904150166156979977376500049432572838442130977276563560919214335085193353192693631718180268513275574741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3704931541882737075601561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4877160343549693133989346321983948901797290777919470591688565637989334148371323689322291595361936687807407221686873143355174142183300303537623796202250510008320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3629744046649996182814720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (49538917396672277000143121702072283420280722673693242993614901871034420653849561305772742686525199167470351308915881818694384566092262074250477536811 : Int) * 3704931541882737075601561 * (4877160343549693133989346321983948901797290777919470591688565637989334148371323689322291595361936687807407221686873143355174142183300303537623796202250510008320 : Int) = (49538917396672277000143121702072283420280722673693242993614901871034420653849561305772742686525199167470351308915881818694384566092262074250477536811 : Int) * 4978187155734534567600338594220213122912095534622997240418904150166156979977376500049432572838442130977276563560919214335085193353192693631718180268513275574741 * (3629744046649996182814720 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G027082F02LogY) * q11EdgeS001G027082F02LogP6) / ((1 : Rat) - (q11EdgeS001G027082F02LogY ^ 2))) = N3.frac (49538917396672277000143121702072283420280722673693242993614901871034420653849561305772742686525199167470351308915881818694384566092262074250477536811) (4877160343549693133989346321983948901797290777919470591688565637989334148371323689322291595361936687807407221686873143355174142183300303537623796202250510008320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4877160343549693133989346321983948901797290777919470591688565637989334148371323689322291595361936687807407221686873143355174142183300303537623796202250510008320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2438580171774846566994673160991974450898645388959735295844282818994667074185661844661145797680968343903703610843436571677587071091650151768811898101125255004160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (49538917396672277000143121702072283420280722673693242993614901871034420653849561305772742686525199167470351308915881818694384566092262074250477536811 : Int) * (2438580171774846566994673160991974450898645388959735295844282818994667074185661844661145797680968343903703610843436571677587071091650151768811898101125255004160 : Int) = (49538917396672277000143121702072283420280722673693242993614901871034420653849561305772742686525199167470351308915881818694384566092262074250477536811 : Int) * 1 * 4877160343549693133989346321983948901797290777919470591688565637989334148371323689322291595361936687807407221686873143355174142183300303537623796202250510008320 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G027082F02LogY) * q11EdgeS001G027082F02LogP6) / ((1 : Rat) - (q11EdgeS001G027082F02LogY ^ 2)))) = N3.frac (49538917396672277000143121702072283420280722673693242993614901871034420653849561305772742686525199167470351308915881818694384566092262074250477536811) (2438580171774846566994673160991974450898645388959735295844282818994667074185661844661145797680968343903703610843436571677587071091650151768811898101125255004160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G027082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G027082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G027082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G027082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((412654122403 : Int) * 1099511627776 - (825308244805 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G027082F02LogUp - q11EdgeS001G027082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (825308244805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (825308244805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (825308244805 : Int) = (1 : Int) * 1099511627776 * (825308244805 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G027082F02LogUp - q11EdgeS001G027082F02LogDown) / q11EdgeS001G027082F02LogDown) = N3.frac (1) (825308244805) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (73901579683780650155236527876865609679817483299963604767823650080373920966667101727244056885004186973668386473476655144704712846361920955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2438580171774846566994673160991974450898645388959735295844282818994667074185661844661145797680968343903703610843436571677587071091650151768811898101125255004160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (487716034354969313398934632198394890179729077791947059168856563798933414837132368932229159536193668780740722168687314335517414218330030353762379620225051000832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-21199735184699399887249707440438257834509448959821830834364442172733357077714432405029643931140971557064874614177850673539957115695721592 : Int) * 2438580171774846566994673160991974450898645388959735295844282818994667074185661844661145797680968343903703610843436571677587071091650151768811898101125255004160 - (49538917396672277000143121702072283420280722673693242993614901871034420653849561305772742686525199167470351308915881818694384566092262074250477536811 : Int) * 73901579683780650155236527876865609679817483299963604767823650080373920966667101727244056885004186973668386473476655144704712846361920955) * (487716034354969313398934632198394890179729077791947059168856563798933414837132368932229159536193668780740722168687314335517414218330030353762379620225051000832 : Int) = (-139908386513942518001616673384127717792169851843493909592180731998219362600817402752501165971119683113665824898931409606974030429596981725269482236367513760879 : Int) * 73901579683780650155236527876865609679817483299963604767823650080373920966667101727244056885004186973668386473476655144704712846361920955 * 2438580171774846566994673160991974450898645388959735295844282818994667074185661844661145797680968343903703610843436571677587071091650151768811898101125255004160 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082F02LogY) * q11EdgeS001G027082F02LogP6) / ((1 : Rat) - (q11EdgeS001G027082F02LogY ^ 2))))) = N3.frac (-139908386513942518001616673384127717792169851843493909592180731998219362600817402752501165971119683113665824898931409606974030429596981725269482236367513760879) (487716034354969313398934632198394890179729077791947059168856563798933414837132368932229159536193668780740722168687314335517414218330030353762379620225051000832) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G027082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (487716034354969313398934632198394890179729077791947059168856563798933414837132368932229159536193668780740722168687314335517414218330030353762379620225051000832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (46512225566384250011342490405883301752064616946406083981404930477040616496766316312048831895465247037958214012974482949783078595955851588608015024206643200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-139908386513942518001616673384127717792169851843493909592180731998219362600817402752501165971119683113665824898931409606974030429596981725269482236367513760879 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 487716034354969313398934632198394890179729077791947059168856563798933414837132368932229159536193668780740722168687314335517414218330030353762379620225051000832) * (46512225566384250011342490405883301752064616946406083981404930477040616496766316312048831895465247037958214012974482949783078595955851588608015024206643200000000000000000000 : Int) = (147856386577718687407116849345462594833632588758101502446743862065918687080597950080467473428154977544086039056048913534755855996480944996474010189073295565103630822942485697 : Int) * 487716034354969313398934632198394890179729077791947059168856563798933414837132368932229159536193668780740722168687314335517414218330030353762379620225051000832 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082F02LogY) * q11EdgeS001G027082F02LogP6) / ((1 : Rat) - (q11EdgeS001G027082F02LogY ^ 2))))) + ((q11EdgeS001G027082F02LogK : Rat) * L2.lo)) = N3.frac (147856386577718687407116849345462594833632588758101502446743862065918687080597950080467473428154977544086039056048913534755855996480944996474010189073295565103630822942485697) (46512225566384250011342490405883301752064616946406083981404930477040616496766316312048831895465247037958214012974482949783078595955851588608015024206643200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (73901579683780650155236527876865609679817483299963604767823650080373920966667101727244056885004186973668386473476655144704712846361920955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2438580171774846566994673160991974450898645388959735295844282818994667074185661844661145797680968343903703610843436571677587071091650151768811898101125255004160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2438580171774846566994673160991974450898645388959735295844282818994667074185661844661145797680968343903703610843436571677587071091650151768811898101125255004160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-21199735184699399887249707440438257834509448959821830834364442172733357077714432405029643931140971557064874614177850673539957115695721592 : Int) * 2438580171774846566994673160991974450898645388959735295844282818994667074185661844661145797680968343903703610843436571677587071091650151768811898101125255004160 + (49538917396672277000143121702072283420280722673693242993614901871034420653849561305772742686525199167470351308915881818694384566092262074250477536811 : Int) * 73901579683780650155236527876865609679817483299963604767823650080373920966667101727244056885004186973668386473476655144704712846361920955) * (2438580171774846566994673160991974450898645388959735295844282818994667074185661844661145797680968343903703610843436571677587071091650151768811898101125255004160 : Int) = (-699541932470634755214738812920352345556704692376908102613517174003867009262018172454806707244052930195278726159716345417038388510596139494162887033336613730773 : Int) * 73901579683780650155236527876865609679817483299963604767823650080373920966667101727244056885004186973668386473476655144704712846361920955 * 2438580171774846566994673160991974450898645388959735295844282818994667074185661844661145797680968343903703610843436571677587071091650151768811898101125255004160 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082F02LogY) * q11EdgeS001G027082F02LogP6) / ((1 : Rat) - (q11EdgeS001G027082F02LogY ^ 2))))) = N3.frac (-699541932470634755214738812920352345556704692376908102613517174003867009262018172454806707244052930195278726159716345417038388510596139494162887033336613730773) (2438580171774846566994673160991974450898645388959735295844282818994667074185661844661145797680968343903703610843436571677587071091650151768811898101125255004160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2438580171774846566994673160991974450898645388959735295844282818994667074185661844661145797680968343903703610843436571677587071091650151768811898101125255004160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (825308244805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2438580171774846566994673160991974450898645388959735295844282818994667074185661844661145797680968343903703610843436571677587071091650151768811898101125255004160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-699541932470634755214738812920352345556704692376908102613517174003867009262018172454806707244052930195278726159716345417038388510596139494162887033336613730773 : Int) * 825308244805 + (1 : Int) * 2438580171774846566994673160991974450898645388959735295844282818994667074185661844661145797680968343903703610843436571677587071091650151768811898101125255004160) * (2438580171774846566994673160991974450898645388959735295844282818994667074185661844661145797680968343903703610843436571677587071091650151768811898101125255004160 : Int) = (-699541932467680004444799488047700865489206986639022619586690749307146045769335199252159444681957283135204075481025669676620796607029227361487903254832821205461 : Int) * 2438580171774846566994673160991974450898645388959735295844282818994667074185661844661145797680968343903703610843436571677587071091650151768811898101125255004160 * 825308244805 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082F02LogY) * q11EdgeS001G027082F02LogP6) / ((1 : Rat) - (q11EdgeS001G027082F02LogY ^ 2))))) + ((q11EdgeS001G027082F02LogUp - q11EdgeS001G027082F02LogDown) / q11EdgeS001G027082F02LogDown)) = N3.frac (-699541932467680004444799488047700865489206986639022619586690749307146045769335199252159444681957283135204075481025669676620796607029227361487903254832821205461) (2438580171774846566994673160991974450898645388959735295844282818994667074185661844661145797680968343903703610843436571677587071091650151768811898101125255004160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G027082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2438580171774846566994673160991974450898645388959735295844282818994667074185661844661145797680968343903703610843436571677587071091650151768811898101125255004160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (46512225566384250011342490405883301752064616946406083981404930477040616496766316312048831895465247037958214012974482949783078595955851588608015024206643200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-699541932467680004444799488047700865489206986639022619586690749307146045769335199252159444681957283135204075481025669676620796607029227361487903254832821205461 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 2438580171774846566994673160991974450898645388959735295844282818994667074185661844661145797680968343903703610843436571677587071091650151768811898101125255004160) * (46512225566384250011342490405883301752064616946406083981404930477040616496766316312048831895465247037958214012974482949783078595955851588608015024206643200000000000000000000 : Int) = (147856386579664804533113949788955712286380232007296731035395636236388914202217617679293304279606268469234636353756208381820215157765827811324768613497714936856904967887737663 : Int) * 2438580171774846566994673160991974450898645388959735295844282818994667074185661844661145797680968343903703610843436571677587071091650151768811898101125255004160 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082F02LogY) * q11EdgeS001G027082F02LogP6) / ((1 : Rat) - (q11EdgeS001G027082F02LogY ^ 2))))) + ((q11EdgeS001G027082F02LogUp - q11EdgeS001G027082F02LogDown) / q11EdgeS001G027082F02LogDown)) + ((q11EdgeS001G027082F02LogK : Rat) * L2.hi)) = N3.frac (147856386579664804533113949788955712286380232007296731035395636236388914202217617679293304279606268469234636353756208381820215157765827811324768613497714936856904967887737663) (46512225566384250011342490405883301752064616946406083981404930477040616496766316312048831895465247037958214012974482949783078595955851588608015024206643200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (46512225566384250011342490405883301752064616946406083981404930477040616496766316312048831895465247037958214012974482949783078595955851588608015024206643200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3495206137816 : Int) * 46512225566384250011342490405883301752064616946406083981404930477040616496766316312048831895465247037958214012974482949783078595955851588608015024206643200000000000000000000 ≤ (147856386577718687407116849345462594833632588758101502446743862065918687080597950080467473428154977544086039056048913534755855996480944996474010189073295565103630822942485697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36484321657019746103728444408259775223509008439319116797950197818820910265983496669385603902504454030938354604831963077786372975953227166985607197915657061258894736067919872 rfl
  have hInt115 : (147856386577718687407116849345462594833632588758101502446743862065918687080597950080467473428154977544086039056048913534755855996480944996474010189073295565103630822942485697 : Int) * 1099511627776 < ((3495206137816 : Int)+1) * 46512225566384250011342490405883301752064616946406083981404930477040616496766316312048831895465247037958214012974482949783078595955851588608015024206643200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10027903909364503907614045997623526528555608507086967183454732658219706230782819642663227992960793007019859408142519871996705620002624421622407826290986138741105263932080127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082F02LogY) * q11EdgeS001G027082F02LogP6) / ((1 : Rat) - (q11EdgeS001G027082F02LogY ^ 2))))) + ((q11EdgeS001G027082F02LogK : Rat) * L2.lo))) = N3.frac (3495206137816) 1099511627776 := root129_rdn_cert (3495206137816 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (46512225566384250011342490405883301752064616946406083981404930477040616496766316312048831895465247037958214012974482949783078595955851588608015024206643200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3495206137863 : Int)-1) * 46512225566384250011342490405883301752064616946406083981404930477040616496766316312048831895465247037958214012974482949783078595955851588608015024206643200000000000000000000 < (147856386579664804533113949788955712286380232007296731035395636236388914202217617679293304279606268469234636353756208381820215157765827811324768613497714936856904967887737663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36700354651167041263262963660943887298920016425562593057394929711416394575767572109988273797774279770123140093316263846404380979950275838055335404519800027587446275192127487 rfl
  have hInt119 : (147856386579664804533113949788955712286380232007296731035395636236388914202217617679293304279606268469234636353756208381820215157765827811324768613497714936856904967887737663 : Int) * 1099511627776 ≤ (3495206137863 : Int) * 46512225566384250011342490405883301752064616946406083981404930477040616496766316312048831895465247037958214012974482949783078595955851588608015024206643200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9811870915217208748079526744939414453144600520843490924010000765624221920998744202060558097690967267835073919658219103378697616005575750552679619686843172412553724807872512 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082F02LogY) * q11EdgeS001G027082F02LogP6) / ((1 : Rat) - (q11EdgeS001G027082F02LogY ^ 2))))) + ((q11EdgeS001G027082F02LogUp - q11EdgeS001G027082F02LogDown) / q11EdgeS001G027082F02LogDown)) + ((q11EdgeS001G027082F02LogK : Rat) * L2.hi))) = N3.frac (3495206137863) 1099511627776 := root129_rup_cert (3495206137863 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G027082F02LogPositive.lo = N3.frac (436900767227) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G027082F02LogPositive.hi = N3.frac (3495206137863) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3495206137816 : Int) * 137438953472 = (436900767227 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082F02LogY) * q11EdgeS001G027082F02LogP6) / ((1 : Rat) - (q11EdgeS001G027082F02LogY ^ 2))))) + ((q11EdgeS001G027082F02LogK : Rat) * L2.lo))) = q11EdgeS001G027082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3495206137863 : Int) * 1099511627776 = (3495206137863 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G027082F02LogY * q11EdgeS001G027082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082F02LogY) * q11EdgeS001G027082F02LogP6) / ((1 : Rat) - (q11EdgeS001G027082F02LogY ^ 2))))) + ((q11EdgeS001G027082F02LogUp - q11EdgeS001G027082F02LogDown) / q11EdgeS001G027082F02LogDown)) + ((q11EdgeS001G027082F02LogK : Rat) * L2.hi))) = q11EdgeS001G027082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G027082F02LogValue : QI := ⟨((436900767227 : Rat) / 137438953472), ((3495206137863 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G027082F02LogValue_exact : logI q11EdgeS001G027082F02LogArgument = q11EdgeS001G027082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G027082F02LogArgument q11EdgeS001G027082F02LogK q11EdgeS001G027082F02LogPositive q11EdgeS001G027082F02LogValue q11EdgeS001G027082F02LogK_exact q11EdgeS001G027082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F02LogArgument = N3.frac (2358280825820566184192162034414522215954441) (98181391841682553141533422393886025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98181391841682553141533422393886025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98181391841682553141533422393886024999999 rfl
  have hInt7 : (0 : Int) * 98181391841682553141533422393886025000000 < (2358280825820566184192162034414522215954441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2358280825820566184192162034414522215954440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G027082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082F02LogPositive.lo = N3.frac (436900767227) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G027082F02LogPositive.hi = N3.frac (3495206137863) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G027082F02LogValue.lo = N3.frac (436900767227) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G027082F02LogValue.hi = N3.frac (3495206137863) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (436900767227 : Int) * 137438953472 = (436900767227 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G027082F02LogPositive.lo = q11EdgeS001G027082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3495206137863 : Int) * 1099511627776 = (3495206137863 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G027082F02LogPositive.hi = q11EdgeS001G027082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G027082F02AtanMagnitude : Rat := ((1535221718128173919229 : Rat) / 37082367887500000000)
def q11EdgeS001G027082F02AtanReduced : Rat := ((37082367887500000000 : Rat) / 1535221718128173919229)
def q11EdgeS001G027082F02AtanRatio : Rat := ((37082367887500000000 : Rat) / 1535221718128173919229)
def q11EdgeS001G027082F02AtanDown : Rat := ((26558049691 : Rat) / 1099511627776)
def q11EdgeS001G027082F02AtanUp : Rat := ((6639512423 : Rat) / 274877906944)
def q11EdgeS001G027082F02AtanIndex : Nat := 0
theorem q11EdgeS001G027082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G027082F02AtanArgument = q11EdgeS001G027082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G027082F02AtanArgument = N3.frac (1535221718128173919229) (37082367887500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt5 : (0 : Int) * 37082367887500000000 ≤ (1535221718128173919229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1535221718128173919229 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G027082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G027082F02AtanMagnitude = N3.frac (1535221718128173919229) (37082367887500000000) := rfl
  have hInt8 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1535221718128173919229 : Int) * 37082367887500000000 = (1535221718128173919229 : Int) * 37082367887500000000 := rfl
  have hBridge11 : q11EdgeS001G027082F02AtanArgument = q11EdgeS001G027082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G027082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G027082F02AtanMagnitude = q11EdgeS001G027082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G027082F02AtanMagnitude = N3.frac (1535221718128173919229) (37082367887500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt5 : (1 : Int) * 37082367887500000000 < (1535221718128173919229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1498139350240673919228 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G027082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1535221718128173919229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1535221718128173919229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 37082367887500000000 * (1535221718128173919229 : Int) = (37082367887500000000 : Int) * 1 * (1535221718128173919229 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G027082F02AtanMagnitude) = N3.frac (37082367887500000000) (1535221718128173919229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G027082F02AtanReduced = N3.frac (37082367887500000000) (1535221718128173919229) := rfl
  have hInt14 : (1535221718128173919229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1535221718128173919229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (37082367887500000000 : Int) * 1535221718128173919229 = (37082367887500000000 : Int) * 1535221718128173919229 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G027082F02AtanMagnitude) = q11EdgeS001G027082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G027082F02AtanIndex_exact : atIdx q11EdgeS001G027082F02AtanReduced = q11EdgeS001G027082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G027082F02AtanReduced = N3.frac (37082367887500000000) (1535221718128173919229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1535221718128173919229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1535221718128173919228 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (37082367887500000000 : Int) * 8 < (1 : Int) * 1535221718128173919229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1238562775028173919228 rfl
  have hBridge13 : q11EdgeS001G027082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G027082F02AtanIndex]
theorem q11EdgeS001G027082F02AtanRatio_exact : (q11EdgeS001G027082F02AtanReduced - (q11EdgeS001G027082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G027082F02AtanReduced * ((q11EdgeS001G027082F02AtanIndex : Rat) / 4)) = q11EdgeS001G027082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G027082F02AtanReduced = N3.frac (37082367887500000000) (1535221718128173919229) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G027082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G027082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G027082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G027082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1535221718128173919229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1535221718128173919229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((37082367887500000000 : Int) * 1 - (0 : Int) * 1535221718128173919229) * (1535221718128173919229 : Int) = (37082367887500000000 : Int) * 1535221718128173919229 * 1 := rfl
  have hBridge16 : (q11EdgeS001G027082F02AtanReduced - ((q11EdgeS001G027082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (37082367887500000000) (1535221718128173919229) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1535221718128173919229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37082367887500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1535221718128173919229 * 1 := rfl
  have hBridge22 : (q11EdgeS001G027082F02AtanReduced * ((q11EdgeS001G027082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G027082F02AtanReduced * ((q11EdgeS001G027082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1535221718128173919229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1535221718128173919229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (37082367887500000000 : Int) * 1 * (1535221718128173919229 : Int) = (37082367887500000000 : Int) * 1535221718128173919229 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082F02AtanReduced - ((q11EdgeS001G027082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082F02AtanReduced * ((q11EdgeS001G027082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (37082367887500000000) (1535221718128173919229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G027082F02AtanRatio = N3.frac (37082367887500000000) (1535221718128173919229) := rfl
  have hInt35 : (1535221718128173919229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1535221718128173919229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (37082367887500000000 : Int) * 1535221718128173919229 = (37082367887500000000 : Int) * 1535221718128173919229 := rfl
  have hBridge38 : ((q11EdgeS001G027082F02AtanReduced - ((q11EdgeS001G027082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082F02AtanReduced * ((q11EdgeS001G027082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G027082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G027082F02AtanDown_exact : rdn q11EdgeS001G027082F02AtanRatio = q11EdgeS001G027082F02AtanDown := by
  have hBridge1 : q11EdgeS001G027082F02AtanRatio = N3.frac (37082367887500000000) (1535221718128173919229) := rfl
  have hInt2 : 0 < (1535221718128173919229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (26558049691 : Int) * 1535221718128173919229 ≤ (37082367887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1023156989225997591761 rfl
  have hInt4 : (37082367887500000000 : Int) * 1099511627776 < ((26558049691 : Int)+1) * 1535221718128173919229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 512064728902176327467 rfl
  have hBridge5 : (rdn q11EdgeS001G027082F02AtanRatio) = N3.frac (26558049691) 1099511627776 := root129_rdn_cert (26558049691 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082F02AtanDown = N3.frac (26558049691) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26558049691 : Int) * 1099511627776 = (26558049691 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G027082F02AtanRatio) = q11EdgeS001G027082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G027082F02AtanUp_exact : rup q11EdgeS001G027082F02AtanRatio = q11EdgeS001G027082F02AtanUp := by
  have hBridge1 : q11EdgeS001G027082F02AtanRatio = N3.frac (37082367887500000000) (1535221718128173919229) := rfl
  have hInt2 : 0 < (1535221718128173919229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((26558049692 : Int)-1) * 1535221718128173919229 < (37082367887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1023156989225997591760 rfl
  have hInt4 : (37082367887500000000 : Int) * 1099511627776 ≤ (26558049692 : Int) * 1535221718128173919229 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 512064728902176327468 rfl
  have hBridge5 : (rup q11EdgeS001G027082F02AtanRatio) = N3.frac (26558049692) 1099511627776 := root129_rup_cert (26558049692 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082F02AtanUp = N3.frac (6639512423) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26558049692 : Int) * 274877906944 = (6639512423 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G027082F02AtanRatio) = q11EdgeS001G027082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G027082F02AtanH0 : Rat := ((8945756341473612834946275987534123884417022647377183235013267470540306428003769558471252350147970419511656192913326223607133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G027082F02AtanH1 : Rat := ((2466201762530912594203439684800165973848509438913329085974130040939756836170080844032130485575805147 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G027082F02AtanH2 : Rat := ((1223914981058423583128609835711941856542914945223482886924292894226153128493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G027082F02AtanH3 : Rat := ((144623036180417063273878236990213829281802654219855 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G027082F02AtanH4 : Rat := ((13291836045730414295008607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G027082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082F02AtanP1 : Rat := ((705330003389625195481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G027082F02AtanP2 : Rat := ((497490413681608689746786425839607462821361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G027082F02AtanP3 : Rat := ((350894915168355097864547281614949550829927309848162219407469641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G027082F02AtanP4 : Rat := ((247496711705098146597625694765811331790513158059049761643767881274173093866197892321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G027082F02AtanP5 : Rat := ((174566856505877965534001337274437497322834319809772681507407998551975668746003532043612522816799813801401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G027082F02AtanP6 : Rat := ((123127241491007120538337438768498863397695344398655660897796479907386389277982162368249145159219957738856808937418266336668881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G027082F02AtanH6_exact : hsum (-q11EdgeS001G027082F02AtanDown ^ 2) 6 0 = q11EdgeS001G027082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G027082F02AtanDown = N3.frac (26558049691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26558049691 : Int) * (26558049691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705330003389625195481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanDown) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F02AtanDown ^ 2) = (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanDown) := pow_two q11EdgeS001G027082F02AtanDown
  have hBridge8 : (q11EdgeS001G027082F02AtanDown ^ 2) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F02AtanDown ^ 2)) = N3.frac (-705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G027082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G027082F02AtanH5_exact : hsum (-q11EdgeS001G027082F02AtanDown ^ 2) 5 1 = q11EdgeS001G027082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G027082F02AtanDown = N3.frac (26558049691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26558049691 : Int) * (26558049691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705330003389625195481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanDown) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F02AtanDown ^ 2) = (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanDown) := pow_two q11EdgeS001G027082F02AtanDown
  have hBridge8 : (q11EdgeS001G027082F02AtanDown ^ 2) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F02AtanDown ^ 2)) = N3.frac (-705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-705330003389625195481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F02AtanDown ^ 2)) * q11EdgeS001G027082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082F02AtanDown ^ 2)) * q11EdgeS001G027082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082F02AtanDown ^ 2)) * q11EdgeS001G027082F02AtanH6)) = q11EdgeS001G027082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F02AtanDown ^ 2) 5 0 q11EdgeS001G027082F02AtanH6 q11EdgeS001G027082F02AtanH5 q11EdgeS001G027082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7c06e68a5411890b : q11EdgeS001G027082F02AtanH4 = N3.frac (13291836045730414295008607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G027082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F02AtanH4_exact : hsum (-q11EdgeS001G027082F02AtanDown ^ 2) 4 2 = q11EdgeS001G027082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G027082F02AtanDown = N3.frac (26558049691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26558049691 : Int) * (26558049691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705330003389625195481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanDown) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F02AtanDown ^ 2) = (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanDown) := pow_two q11EdgeS001G027082F02AtanDown
  have hBridge8 : (q11EdgeS001G027082F02AtanDown ^ 2) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F02AtanDown ^ 2)) = N3.frac (-705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F02AtanH4 = N3.frac (13291836045730414295008607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7c06e68a5411890b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-705330003389625195481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-705330003389625195481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F02AtanDown ^ 2)) * q11EdgeS001G027082F02AtanH5) = N3.frac (-705330003389625195481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-705330003389625195481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291836045730414295008607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082F02AtanDown ^ 2)) * q11EdgeS001G027082F02AtanH5)) = N3.frac (13291836045730414295008607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291836045730414295008607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291836045730414295008607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082F02AtanDown ^ 2)) * q11EdgeS001G027082F02AtanH5)) = q11EdgeS001G027082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F02AtanDown ^ 2) 4 1 q11EdgeS001G027082F02AtanH5 q11EdgeS001G027082F02AtanH4 q11EdgeS001G027082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b3a3e6471cef457c : q11EdgeS001G027082F02AtanH3 = N3.frac (144623036180417063273878236990213829281802654219855) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G027082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F02AtanH3_exact : hsum (-q11EdgeS001G027082F02AtanDown ^ 2) 3 3 = q11EdgeS001G027082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G027082F02AtanDown = N3.frac (26558049691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26558049691 : Int) * (26558049691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705330003389625195481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanDown) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F02AtanDown ^ 2) = (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanDown) := pow_two q11EdgeS001G027082F02AtanDown
  have hBridge8 : (q11EdgeS001G027082F02AtanDown ^ 2) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F02AtanDown ^ 2)) = N3.frac (-705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F02AtanH3 = N3.frac (144623036180417063273878236990213829281802654219855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b3a3e6471cef457c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F02AtanH4 = N3.frac (13291836045730414295008607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7c06e68a5411890b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-705330003389625195481 : Int) * (13291836045730414295008607 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-9375130763189375469508778385455666304952504967 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F02AtanDown ^ 2)) * q11EdgeS001G027082F02AtanH4) = N3.frac (-9375130763189375469508778385455666304952504967) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-9375130763189375469508778385455666304952504967 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144623036180417063273878236990213829281802654219855 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082F02AtanDown ^ 2)) * q11EdgeS001G027082F02AtanH4)) = N3.frac (144623036180417063273878236990213829281802654219855) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144623036180417063273878236990213829281802654219855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144623036180417063273878236990213829281802654219855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082F02AtanDown ^ 2)) * q11EdgeS001G027082F02AtanH4)) = q11EdgeS001G027082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F02AtanDown ^ 2) 3 2 q11EdgeS001G027082F02AtanH4 q11EdgeS001G027082F02AtanH3 q11EdgeS001G027082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_966156552874e2cc : q11EdgeS001G027082F02AtanH2 = N3.frac (1223914981058423583128609835711941856542914945223482886924292894226153128493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G027082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F02AtanH2_exact : hsum (-q11EdgeS001G027082F02AtanDown ^ 2) 2 4 = q11EdgeS001G027082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G027082F02AtanDown = N3.frac (26558049691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26558049691 : Int) * (26558049691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705330003389625195481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanDown) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F02AtanDown ^ 2) = (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanDown) := pow_two q11EdgeS001G027082F02AtanDown
  have hBridge8 : (q11EdgeS001G027082F02AtanDown ^ 2) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F02AtanDown ^ 2)) = N3.frac (-705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F02AtanH2 = N3.frac (1223914981058423583128609835711941856542914945223482886924292894226153128493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_966156552874e2cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F02AtanH3 = N3.frac (144623036180417063273878236990213829281802654219855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b3a3e6471cef457c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-705330003389625195481 : Int) * (144623036180417063273878236990213829281802654219855 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-102006966599351454523066460580134985106279062264210210796040653926475255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F02AtanDown ^ 2)) * q11EdgeS001G027082F02AtanH3) = N3.frac (-102006966599351454523066460580134985106279062264210210796040653926475255) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-102006966599351454523066460580134985106279062264210210796040653926475255 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223914981058423583128609835711941856542914945223482886924292894226153128493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082F02AtanDown ^ 2)) * q11EdgeS001G027082F02AtanH3)) = N3.frac (1223914981058423583128609835711941856542914945223482886924292894226153128493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223914981058423583128609835711941856542914945223482886924292894226153128493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223914981058423583128609835711941856542914945223482886924292894226153128493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082F02AtanDown ^ 2)) * q11EdgeS001G027082F02AtanH3)) = q11EdgeS001G027082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F02AtanDown ^ 2) 2 3 q11EdgeS001G027082F02AtanH3 q11EdgeS001G027082F02AtanH2 q11EdgeS001G027082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_367a6767b7f1b0fe : q11EdgeS001G027082F02AtanH1 = N3.frac (2466201762530912594203439684800165973848509438913329085974130040939756836170080844032130485575805147) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G027082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F02AtanH1_exact : hsum (-q11EdgeS001G027082F02AtanDown ^ 2) 1 5 = q11EdgeS001G027082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G027082F02AtanDown = N3.frac (26558049691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26558049691 : Int) * (26558049691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705330003389625195481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanDown) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F02AtanDown ^ 2) = (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanDown) := pow_two q11EdgeS001G027082F02AtanDown
  have hBridge8 : (q11EdgeS001G027082F02AtanDown ^ 2) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F02AtanDown ^ 2)) = N3.frac (-705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F02AtanH1 = N3.frac (2466201762530912594203439684800165973848509438913329085974130040939756836170080844032130485575805147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_367a6767b7f1b0fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F02AtanH2 = N3.frac (1223914981058423583128609835711941856542914945223482886924292894226153128493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_966156552874e2cc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-705330003389625195481 : Int) * (1223914981058423583128609835711941856542914945223482886924292894226153128493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-863263957738550962810385825666718517614284408604863314703016094906947106558991244390724835940133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F02AtanDown ^ 2)) * q11EdgeS001G027082F02AtanH2) = N3.frac (-863263957738550962810385825666718517614284408604863314703016094906947106558991244390724835940133) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-863263957738550962810385825666718517614284408604863314703016094906947106558991244390724835940133 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466201762530912594203439684800165973848509438913329085974130040939756836170080844032130485575805147 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082F02AtanDown ^ 2)) * q11EdgeS001G027082F02AtanH2)) = N3.frac (2466201762530912594203439684800165973848509438913329085974130040939756836170080844032130485575805147) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466201762530912594203439684800165973848509438913329085974130040939756836170080844032130485575805147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466201762530912594203439684800165973848509438913329085974130040939756836170080844032130485575805147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082F02AtanDown ^ 2)) * q11EdgeS001G027082F02AtanH2)) = q11EdgeS001G027082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F02AtanDown ^ 2) 1 4 q11EdgeS001G027082F02AtanH2 q11EdgeS001G027082F02AtanH1 q11EdgeS001G027082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cc39d61ce5965a56 : q11EdgeS001G027082F02AtanH0 = N3.frac (8945756341473612834946275987534123884417022647377183235013267470540306428003769558471252350147970419511656192913326223607133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G027082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F02AtanH0_exact : hsum (-q11EdgeS001G027082F02AtanDown ^ 2) 0 6 = q11EdgeS001G027082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G027082F02AtanDown = N3.frac (26558049691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26558049691 : Int) * (26558049691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705330003389625195481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanDown) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F02AtanDown ^ 2) = (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanDown) := pow_two q11EdgeS001G027082F02AtanDown
  have hBridge8 : (q11EdgeS001G027082F02AtanDown ^ 2) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F02AtanDown ^ 2)) = N3.frac (-705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F02AtanH0 = N3.frac (8945756341473612834946275987534123884417022647377183235013267470540306428003769558471252350147970419511656192913326223607133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc39d61ce5965a56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F02AtanH1 = N3.frac (2466201762530912594203439684800165973848509438913329085974130040939756836170080844032130485575805147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_367a6767b7f1b0fe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-705330003389625195481 : Int) * (2466201762530912594203439684800165973848509438913329085974130040939756836170080844032130485575805147 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1739486097525428211483943456312260135407924776076236944967199873037582284585180920468798967707166413748297972243840940707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F02AtanDown ^ 2)) * q11EdgeS001G027082F02AtanH1) = N3.frac (-1739486097525428211483943456312260135407924776076236944967199873037582284585180920468798967707166413748297972243840940707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1739486097525428211483943456312260135407924776076236944967199873037582284585180920468798967707166413748297972243840940707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945756341473612834946275987534123884417022647377183235013267470540306428003769558471252350147970419511656192913326223607133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082F02AtanDown ^ 2)) * q11EdgeS001G027082F02AtanH1)) = N3.frac (8945756341473612834946275987534123884417022647377183235013267470540306428003769558471252350147970419511656192913326223607133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945756341473612834946275987534123884417022647377183235013267470540306428003769558471252350147970419511656192913326223607133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945756341473612834946275987534123884417022647377183235013267470540306428003769558471252350147970419511656192913326223607133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082F02AtanDown ^ 2)) * q11EdgeS001G027082F02AtanH1)) = q11EdgeS001G027082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F02AtanDown ^ 2) 0 5 q11EdgeS001G027082F02AtanH1 q11EdgeS001G027082F02AtanH0 q11EdgeS001G027082F02AtanH1_exact hBridge33
theorem q11EdgeS001G027082F02AtanP0_exact : (q11EdgeS001G027082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G027082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G027082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b1d8dbe8429c1c68 : q11EdgeS001G027082F02AtanP1 = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G027082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F02AtanP1_exact : (q11EdgeS001G027082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G027082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G027082F02AtanP1 = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b1d8dbe8429c1c68
  have hBridge2 : q11EdgeS001G027082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082F02AtanDown = N3.frac (26558049691) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26558049691 : Int) * (26558049691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705330003389625195481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanDown) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F02AtanDown ^ 2) = (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanDown) := pow_two q11EdgeS001G027082F02AtanDown
  have hBridge10 : (q11EdgeS001G027082F02AtanDown ^ 2) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (705330003389625195481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705330003389625195481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F02AtanP0 * (q11EdgeS001G027082F02AtanDown ^ 2)) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (705330003389625195481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (705330003389625195481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F02AtanP0 * (q11EdgeS001G027082F02AtanDown ^ 2)) = q11EdgeS001G027082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F02AtanDown ^ 2) 0 q11EdgeS001G027082F02AtanP0 q11EdgeS001G027082F02AtanP1 q11EdgeS001G027082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0b18619d29749a75 : q11EdgeS001G027082F02AtanP2 = N3.frac (497490413681608689746786425839607462821361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G027082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F02AtanP2_exact : (q11EdgeS001G027082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G027082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G027082F02AtanP2 = N3.frac (497490413681608689746786425839607462821361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b18619d29749a75
  have hBridge2 : q11EdgeS001G027082F02AtanP1 = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b1d8dbe8429c1c68
  have hBridge3 : q11EdgeS001G027082F02AtanDown = N3.frac (26558049691) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26558049691 : Int) * (26558049691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705330003389625195481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanDown) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F02AtanDown ^ 2) = (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanDown) := pow_two q11EdgeS001G027082F02AtanDown
  have hBridge10 : (q11EdgeS001G027082F02AtanDown ^ 2) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (705330003389625195481 : Int) * (705330003389625195481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (497490413681608689746786425839607462821361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F02AtanP1 * (q11EdgeS001G027082F02AtanDown ^ 2)) = N3.frac (497490413681608689746786425839607462821361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (497490413681608689746786425839607462821361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (497490413681608689746786425839607462821361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F02AtanP1 * (q11EdgeS001G027082F02AtanDown ^ 2)) = q11EdgeS001G027082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F02AtanDown ^ 2) 1 q11EdgeS001G027082F02AtanP1 q11EdgeS001G027082F02AtanP2 q11EdgeS001G027082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c958f4bb357d5e6b : q11EdgeS001G027082F02AtanP3 = N3.frac (350894915168355097864547281614949550829927309848162219407469641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G027082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F02AtanP3_exact : (q11EdgeS001G027082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G027082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G027082F02AtanP3 = N3.frac (350894915168355097864547281614949550829927309848162219407469641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c958f4bb357d5e6b
  have hBridge2 : q11EdgeS001G027082F02AtanP2 = N3.frac (497490413681608689746786425839607462821361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b18619d29749a75
  have hBridge3 : q11EdgeS001G027082F02AtanDown = N3.frac (26558049691) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26558049691 : Int) * (26558049691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705330003389625195481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanDown) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F02AtanDown ^ 2) = (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanDown) := pow_two q11EdgeS001G027082F02AtanDown
  have hBridge10 : (q11EdgeS001G027082F02AtanDown ^ 2) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (497490413681608689746786425839607462821361 : Int) * (705330003389625195481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (350894915168355097864547281614949550829927309848162219407469641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F02AtanP2 * (q11EdgeS001G027082F02AtanDown ^ 2)) = N3.frac (350894915168355097864547281614949550829927309848162219407469641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (350894915168355097864547281614949550829927309848162219407469641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (350894915168355097864547281614949550829927309848162219407469641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F02AtanP2 * (q11EdgeS001G027082F02AtanDown ^ 2)) = q11EdgeS001G027082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F02AtanDown ^ 2) 2 q11EdgeS001G027082F02AtanP2 q11EdgeS001G027082F02AtanP3 q11EdgeS001G027082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4f477751c4822c60 : q11EdgeS001G027082F02AtanP4 = N3.frac (247496711705098146597625694765811331790513158059049761643767881274173093866197892321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G027082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F02AtanP4_exact : (q11EdgeS001G027082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G027082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G027082F02AtanP4 = N3.frac (247496711705098146597625694765811331790513158059049761643767881274173093866197892321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4f477751c4822c60
  have hBridge2 : q11EdgeS001G027082F02AtanP3 = N3.frac (350894915168355097864547281614949550829927309848162219407469641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c958f4bb357d5e6b
  have hBridge3 : q11EdgeS001G027082F02AtanDown = N3.frac (26558049691) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26558049691 : Int) * (26558049691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705330003389625195481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanDown) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F02AtanDown ^ 2) = (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanDown) := pow_two q11EdgeS001G027082F02AtanDown
  have hBridge10 : (q11EdgeS001G027082F02AtanDown ^ 2) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (350894915168355097864547281614949550829927309848162219407469641 : Int) * (705330003389625195481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (247496711705098146597625694765811331790513158059049761643767881274173093866197892321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F02AtanP3 * (q11EdgeS001G027082F02AtanDown ^ 2)) = N3.frac (247496711705098146597625694765811331790513158059049761643767881274173093866197892321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (247496711705098146597625694765811331790513158059049761643767881274173093866197892321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (247496711705098146597625694765811331790513158059049761643767881274173093866197892321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F02AtanP3 * (q11EdgeS001G027082F02AtanDown ^ 2)) = q11EdgeS001G027082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F02AtanDown ^ 2) 3 q11EdgeS001G027082F02AtanP3 q11EdgeS001G027082F02AtanP4 q11EdgeS001G027082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_02a4c76159c67985 : q11EdgeS001G027082F02AtanP5 = N3.frac (174566856505877965534001337274437497322834319809772681507407998551975668746003532043612522816799813801401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G027082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F02AtanP5_exact : (q11EdgeS001G027082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G027082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G027082F02AtanP5 = N3.frac (174566856505877965534001337274437497322834319809772681507407998551975668746003532043612522816799813801401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_02a4c76159c67985
  have hBridge2 : q11EdgeS001G027082F02AtanP4 = N3.frac (247496711705098146597625694765811331790513158059049761643767881274173093866197892321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4f477751c4822c60
  have hBridge3 : q11EdgeS001G027082F02AtanDown = N3.frac (26558049691) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26558049691 : Int) * (26558049691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705330003389625195481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanDown) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F02AtanDown ^ 2) = (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanDown) := pow_two q11EdgeS001G027082F02AtanDown
  have hBridge10 : (q11EdgeS001G027082F02AtanDown ^ 2) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (247496711705098146597625694765811331790513158059049761643767881274173093866197892321 : Int) * (705330003389625195481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (174566856505877965534001337274437497322834319809772681507407998551975668746003532043612522816799813801401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F02AtanP4 * (q11EdgeS001G027082F02AtanDown ^ 2)) = N3.frac (174566856505877965534001337274437497322834319809772681507407998551975668746003532043612522816799813801401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (174566856505877965534001337274437497322834319809772681507407998551975668746003532043612522816799813801401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (174566856505877965534001337274437497322834319809772681507407998551975668746003532043612522816799813801401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F02AtanP4 * (q11EdgeS001G027082F02AtanDown ^ 2)) = q11EdgeS001G027082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F02AtanDown ^ 2) 4 q11EdgeS001G027082F02AtanP4 q11EdgeS001G027082F02AtanP5 q11EdgeS001G027082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_922ac628f01e7a27 : q11EdgeS001G027082F02AtanP6 = N3.frac (123127241491007120538337438768498863397695344398655660897796479907386389277982162368249145159219957738856808937418266336668881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G027082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F02AtanP6_exact : (q11EdgeS001G027082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G027082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G027082F02AtanP6 = N3.frac (123127241491007120538337438768498863397695344398655660897796479907386389277982162368249145159219957738856808937418266336668881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_922ac628f01e7a27
  have hBridge2 : q11EdgeS001G027082F02AtanP5 = N3.frac (174566856505877965534001337274437497322834319809772681507407998551975668746003532043612522816799813801401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_02a4c76159c67985
  have hBridge3 : q11EdgeS001G027082F02AtanDown = N3.frac (26558049691) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26558049691 : Int) * (26558049691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (705330003389625195481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanDown) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F02AtanDown ^ 2) = (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanDown) := pow_two q11EdgeS001G027082F02AtanDown
  have hBridge10 : (q11EdgeS001G027082F02AtanDown ^ 2) = N3.frac (705330003389625195481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (174566856505877965534001337274437497322834319809772681507407998551975668746003532043612522816799813801401 : Int) * (705330003389625195481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (123127241491007120538337438768498863397695344398655660897796479907386389277982162368249145159219957738856808937418266336668881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F02AtanP5 * (q11EdgeS001G027082F02AtanDown ^ 2)) = N3.frac (123127241491007120538337438768498863397695344398655660897796479907386389277982162368249145159219957738856808937418266336668881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123127241491007120538337438768498863397695344398655660897796479907386389277982162368249145159219957738856808937418266336668881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (123127241491007120538337438768498863397695344398655660897796479907386389277982162368249145159219957738856808937418266336668881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F02AtanP5 * (q11EdgeS001G027082F02AtanDown ^ 2)) = q11EdgeS001G027082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F02AtanDown ^ 2) 5 q11EdgeS001G027082F02AtanP5 q11EdgeS001G027082F02AtanP6 q11EdgeS001G027082F02AtanP5_exact hBridge19
def q11EdgeS001G027082F02AtanSeries : QI := ⟨((3733844691056093094249535643066060257914297110229490855694129843274097448569207987837743506549853755887033105035888619417611049413762783209878841640177694363549 : Rat) / (45045 * 2 ^ 520)), ((3733844691196712257721180747555633398705991793591458935261453056140880842816687181192371636982538263070614106768784395238857241135813212554831232463488300134499 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G027082F02AtanShifted : QI := ⟨((3733844691056093094249535643066060257914297110229490855694129843274097448569207987837743506549853755887033105035888619417611049413762783209878841640177694363549 : Rat) / (45045 * 2 ^ 520)), ((3733844691196712257721180747555633398705991793591458935261453056140880842816687181192371636982538263070614106768784395238857241135813212554831232463488300134499 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G027082F02AtanPositive : QI := ⟨((4561057160023216782201999183116345350742843201244800172584074770995898842007581520455643544486447001107298322452668450698931653159393829425452446281413901072835720671282718057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4561057160025898879908692968421197482153825218515813842041454636558417369508934082590427482172853194828177548169581365488009926409756675179516201139372288377566965574102030999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G027082F02AtanValue : QI := ⟨((1700555939647 : Rat) / 1099511627776), ((1700555939649 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7ee32e7739466fcd : q11EdgeS001G027082F02AtanSeries.lo = N3.frac (3733844691056093094249535643066060257914297110229490855694129843274097448569207987837743506549853755887033105035888619417611049413762783209878841640177694363549) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d0b2da8239debe12 : q11EdgeS001G027082F02AtanSeries.hi = N3.frac (3733844691196712257721180747555633398705991793591458935261453056140880842816687181192371636982538263070614106768784395238857241135813212554831232463488300134499) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F02AtanSeries_exact : atser q11EdgeS001G027082F02AtanRatio = q11EdgeS001G027082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G027082F02AtanRatio q11EdgeS001G027082F02AtanDown q11EdgeS001G027082F02AtanUp q11EdgeS001G027082F02AtanH0 q11EdgeS001G027082F02AtanP6 q11EdgeS001G027082F02AtanSeries
    q11EdgeS001G027082F02AtanDown_exact q11EdgeS001G027082F02AtanUp_exact q11EdgeS001G027082F02AtanH0_exact q11EdgeS001G027082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F02AtanDown = N3.frac (26558049691) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G027082F02AtanUp = N3.frac (6639512423) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G027082F02AtanH0 = N3.frac (8945756341473612834946275987534123884417022647377183235013267470540306428003769558471252350147970419511656192913326223607133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc39d61ce5965a56
  have hBridge7 : q11EdgeS001G027082F02AtanP6 = N3.frac (123127241491007120538337438768498863397695344398655660897796479907386389277982162368249145159219957738856808937418266336668881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_922ac628f01e7a27
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (26558049691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26558049691 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G027082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (26558049691 : Int) * (8945756341473612834946275987534123884417022647377183235013267470540306428003769558471252350147970419511656192913326223607133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (237581841440434573835798578992331358680497228035315603175094488526883336733290825869192649910230329604188681125099999902651615476045903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanH0) = N3.frac (237581841440434573835798578992331358680497228035315603175094488526883336733290825869192649910230329604188681125099999902651615476045903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26558049691 : Int) * (123127241491007120538337438768498863397695344398655660897796479907386389277982162368249145159219957738856808937418266336668881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3270019397833924036891992369339462659593014051418855555722124585785250804381719880387591037806835744427479133293647226620324677011365771 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanP6) = N3.frac (3270019397833924036891992369339462659593014051418855555722124585785250804381719880387591037806835744427479133293647226620324677011365771) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3270019397833924036891992369339462659593014051418855555722124585785250804381719880387591037806835744427479133293647226620324677011365771 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3270019397833924036891992369339462659593014051418855555722124585785250804381719880387591037806835744427479133293647226620324677011365771 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanP6) / (13 : Rat)) = N3.frac (3270019397833924036891992369339462659593014051418855555722124585785250804381719880387591037806835744427479133293647226620324677011365771) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((237581841440434573835798578992331358680497228035315603175094488526883336733290825869192649910230329604188681125099999902651615476045903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3270019397833924036891992369339462659593014051418855555722124585785250804381719880387591037806835744427479133293647226620324677011365771 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3733844691056093094249535643066060257914297110229490855694129843274097448569207987837743506549853755887033105035888619417611049413762783209878841640177694363549 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanH0) - ((q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanP6) / (13 : Rat))) = N3.frac (3733844691056093094249535643066060257914297110229490855694129843274097448569207987837743506549853755887033105035888619417611049413762783209878841640177694363549) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((237581841440434573835798578992331358680497228035315603175094488526883336733290825869192649910230329604188681125099999902651615476045903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3270019397833924036891992369339462659593014051418855555722124585785250804381719880387591037806835744427479133293647226620324677011365771 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3733844691056093094272196877493049351489958617349013331925109430650430117570362311217235294624219074658119110927889991126493479807487758490357691651866459156579 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanH0) + ((q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanP6) / (13 : Rat))) = N3.frac (3733844691056093094272196877493049351489958617349013331925109430650430117570362311217235294624219074658119110927889991126493479807487758490357691651866459156579) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6639512423 : Int) * 1099511627776 - (26558049691 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G027082F02AtanUp - q11EdgeS001G027082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3733844691056093094272196877493049351489958617349013331925109430650430117570362311217235294624219074658119110927889991126493479807487758490357691651866459156579 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3733844691196712257721180747555633398705991793591458935261453056140880842816687181192371636982538263070614106768784395238857241135813212554831232463488300134499 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanH0) + ((q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G027082F02AtanUp - q11EdgeS001G027082F02AtanDown)) = N3.frac (3733844691196712257721180747555633398705991793591458935261453056140880842816687181192371636982538263070614106768784395238857241135813212554831232463488300134499) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G027082F02AtanSeries.lo = N3.frac (3733844691056093094249535643066060257914297110229490855694129843274097448569207987837743506549853755887033105035888619417611049413762783209878841640177694363549) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ee32e7739466fcd
  have hBridge52 : q11EdgeS001G027082F02AtanSeries.hi = N3.frac (3733844691196712257721180747555633398705991793591458935261453056140880842816687181192371636982538263070614106768784395238857241135813212554831232463488300134499) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0b2da8239debe12
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3733844691056093094249535643066060257914297110229490855694129843274097448569207987837743506549853755887033105035888619417611049413762783209878841640177694363549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3733844691056093094249535643066060257914297110229490855694129843274097448569207987837743506549853755887033105035888619417611049413762783209878841640177694363549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanH0) - ((q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanP6) / (13 : Rat))) = q11EdgeS001G027082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3733844691196712257721180747555633398705991793591458935261453056140880842816687181192371636982538263070614106768784395238857241135813212554831232463488300134499 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3733844691196712257721180747555633398705991793591458935261453056140880842816687181192371636982538263070614106768784395238857241135813212554831232463488300134499 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanH0) + ((q11EdgeS001G027082F02AtanDown * q11EdgeS001G027082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G027082F02AtanUp - q11EdgeS001G027082F02AtanDown)) = q11EdgeS001G027082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9e59c879c365ae6a : q11EdgeS001G027082F02AtanShifted.lo = N3.frac (3733844691056093094249535643066060257914297110229490855694129843274097448569207987837743506549853755887033105035888619417611049413762783209878841640177694363549) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e1801a2359a8edac : q11EdgeS001G027082F02AtanShifted.hi = N3.frac (3733844691196712257721180747555633398705991793591458935261453056140880842816687181192371636982538263070614106768784395238857241135813212554831232463488300134499) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F02AtanShifted_exact : atanS q11EdgeS001G027082F02AtanReduced = q11EdgeS001G027082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G027082F02AtanReduced q11EdgeS001G027082F02AtanRatio q11EdgeS001G027082F02AtanIndex q11EdgeS001G027082F02AtanSeries q11EdgeS001G027082F02AtanShifted
    q11EdgeS001G027082F02AtanIndex_exact q11EdgeS001G027082F02AtanRatio_exact q11EdgeS001G027082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F02AtanSeries.lo = N3.frac (3733844691056093094249535643066060257914297110229490855694129843274097448569207987837743506549853755887033105035888619417611049413762783209878841640177694363549) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ee32e7739466fcd
  have hBridge5 : q11EdgeS001G027082F02AtanSeries.hi = N3.frac (3733844691196712257721180747555633398705991793591458935261453056140880842816687181192371636982538263070614106768784395238857241135813212554831232463488300134499) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0b2da8239debe12
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3733844691056093094249535643066060257914297110229490855694129843274097448569207987837743506549853755887033105035888619417611049413762783209878841640177694363549 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3733844691056093094249535643066060257914297110229490855694129843274097448569207987837743506549853755887033105035888619417611049413762783209878841640177694363549 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G027082F02AtanSeries.lo) = N3.frac (3733844691056093094249535643066060257914297110229490855694129843274097448569207987837743506549853755887033105035888619417611049413762783209878841640177694363549) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3733844691196712257721180747555633398705991793591458935261453056140880842816687181192371636982538263070614106768784395238857241135813212554831232463488300134499 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3733844691196712257721180747555633398705991793591458935261453056140880842816687181192371636982538263070614106768784395238857241135813212554831232463488300134499 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G027082F02AtanSeries.hi) = N3.frac (3733844691196712257721180747555633398705991793591458935261453056140880842816687181192371636982538263070614106768784395238857241135813212554831232463488300134499) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G027082F02AtanShifted.lo = N3.frac (3733844691056093094249535643066060257914297110229490855694129843274097448569207987837743506549853755887033105035888619417611049413762783209878841640177694363549) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e59c879c365ae6a
  have hBridge17 : q11EdgeS001G027082F02AtanShifted.hi = N3.frac (3733844691196712257721180747555633398705991793591458935261453056140880842816687181192371636982538263070614106768784395238857241135813212554831232463488300134499) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1801a2359a8edac
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3733844691056093094249535643066060257914297110229490855694129843274097448569207987837743506549853755887033105035888619417611049413762783209878841640177694363549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3733844691056093094249535643066060257914297110229490855694129843274097448569207987837743506549853755887033105035888619417611049413762783209878841640177694363549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G027082F02AtanSeries.lo) = q11EdgeS001G027082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3733844691196712257721180747555633398705991793591458935261453056140880842816687181192371636982538263070614106768784395238857241135813212554831232463488300134499 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3733844691196712257721180747555633398705991793591458935261453056140880842816687181192371636982538263070614106768784395238857241135813212554831232463488300134499 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G027082F02AtanSeries.hi) = q11EdgeS001G027082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G027082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e3d57f354ad8cddd : q11EdgeS001G027082F02AtanPositive.lo = N3.frac (4561057160023216782201999183116345350742843201244800172584074770995898842007581520455643544486447001107298322452668450698931653159393829425452446281413901072835720671282718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c648c7ce3f5a5fb9 : q11EdgeS001G027082F02AtanPositive.hi = N3.frac (4561057160025898879908692968421197482153825218515813842041454636558417369508934082590427482172853194828177548169581365488009926409756675179516201139372288377566965574102030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F02AtanPositive_exact : atanP q11EdgeS001G027082F02AtanMagnitude = q11EdgeS001G027082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G027082F02AtanMagnitude q11EdgeS001G027082F02AtanReduced q11EdgeS001G027082F02AtanShifted q11EdgeS001G027082F02AtanPositive
    q11EdgeS001G027082F02AtanReduced_exact q11EdgeS001G027082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F02AtanMagnitude = N3.frac (1535221718128173919229) (37082367887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt7 : (1 : Int) * 37082367887500000000 < (1535221718128173919229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1498139350240673919228 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G027082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G027082F02AtanShifted.lo = N3.frac (3733844691056093094249535643066060257914297110229490855694129843274097448569207987837743506549853755887033105035888619417611049413762783209878841640177694363549) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e59c879c365ae6a
  have hBridge24 : q11EdgeS001G027082F02AtanShifted.hi = N3.frac (3733844691196712257721180747555633398705991793591458935261453056140880842816687181192371636982538263070614106768784395238857241135813212554831232463488300134499) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1801a2359a8edac
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3733844691196712257721180747555633398705991793591458935261453056140880842816687181192371636982538263070614106768784395238857241135813212554831232463488300134499 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4561057160023216782201999183116345350742843201244800172584074770995898842007581520455643544486447001107298322452668450698931653159393829425452446281413901072835720671282718057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082F02AtanShifted.hi) = N3.frac (4561057160023216782201999183116345350742843201244800172584074770995898842007581520455643544486447001107298322452668450698931653159393829425452446281413901072835720671282718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3733844691056093094249535643066060257914297110229490855694129843274097448569207987837743506549853755887033105035888619417611049413762783209878841640177694363549 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4561057160025898879908692968421197482153825218515813842041454636558417369508934082590427482172853194828177548169581365488009926409756675179516201139372288377566965574102030999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082F02AtanShifted.lo) = N3.frac (4561057160025898879908692968421197482153825218515813842041454636558417369508934082590427482172853194828177548169581365488009926409756675179516201139372288377566965574102030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G027082F02AtanPositive.lo = N3.frac (4561057160023216782201999183116345350742843201244800172584074770995898842007581520455643544486447001107298322452668450698931653159393829425452446281413901072835720671282718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3d57f354ad8cddd
  have hBridge46 : q11EdgeS001G027082F02AtanPositive.hi = N3.frac (4561057160025898879908692968421197482153825218515813842041454636558417369508934082590427482172853194828177548169581365488009926409756675179516201139372288377566965574102030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c648c7ce3f5a5fb9
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4561057160023216782201999183116345350742843201244800172584074770995898842007581520455643544486447001107298322452668450698931653159393829425452446281413901072835720671282718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4561057160023216782201999183116345350742843201244800172584074770995898842007581520455643544486447001107298322452668450698931653159393829425452446281413901072835720671282718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082F02AtanShifted.hi) = q11EdgeS001G027082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4561057160025898879908692968421197482153825218515813842041454636558417369508934082590427482172853194828177548169581365488009926409756675179516201139372288377566965574102030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4561057160025898879908692968421197482153825218515813842041454636558417369508934082590427482172853194828177548169581365488009926409756675179516201139372288377566965574102030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082F02AtanShifted.lo) = q11EdgeS001G027082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G027082F02AtanValue_exact : atanI q11EdgeS001G027082F02AtanArgument = q11EdgeS001G027082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G027082F02AtanArgument q11EdgeS001G027082F02AtanMagnitude q11EdgeS001G027082F02AtanPositive q11EdgeS001G027082F02AtanValue
    q11EdgeS001G027082F02AtanMagnitude_exact q11EdgeS001G027082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F02AtanArgument = N3.frac (1535221718128173919229) (37082367887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt7 : (0 : Int) * 37082367887500000000 ≤ (1535221718128173919229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1535221718128173919229 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G027082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082F02AtanPositive.lo = N3.frac (4561057160023216782201999183116345350742843201244800172584074770995898842007581520455643544486447001107298322452668450698931653159393829425452446281413901072835720671282718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3d57f354ad8cddd
  have hBridge10 : q11EdgeS001G027082F02AtanPositive.hi = N3.frac (4561057160025898879908692968421197482153825218515813842041454636558417369508934082590427482172853194828177548169581365488009926409756675179516201139372288377566965574102030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c648c7ce3f5a5fb9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1700555939647 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4561057160023216782201999183116345350742843201244800172584074770995898842007581520455643544486447001107298322452668450698931653159393829425452446281413901072835720671282718057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1329290890979734431134849614549362147405742623872150285019594911467643885577439214256429858958228722843732977488535350662706000651949983436387793727639926720112748749737951232 rfl
  have hInt13 : (4561057160023216782201999183116345350742843201244800172584074770995898842007581520455643544486447001107298322452668450698931653159393829425452446281413901072835720671282718057 : Int) * 1099511627776 < ((1700555939647 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1619706707673899779560032983322621928826230195408046783825902282050163051603532092237908167218178332333500836241983517309497825770238167165355876777628911679887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G027082F02AtanPositive.lo) = N3.frac (1700555939647) 1099511627776 := root129_rdn_cert (1700555939647 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1700555939649 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4561057160025898879908692968421197482153825218515813842041454636558417369508934082590427482172853194828177548169581365488009926409756675179516201139372288377566965574102030999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1329290907667260712161002415349275523490154851222503856786889785120614582880936743401517318354129333571938677134252410872273091912011103591098216719275517625878453218101428223 rfl
  have hInt17 : (4561057160025898879908692968421197482153825218515813842041454636558417369508934082590427482172853194828177548169581365488009926409756675179516201139372288377566965574102030999 : Int) * 1099511627776 ≤ (1700555939649 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1619706690986373498533880182522708552741817968057693212058607408397192354300034563092820707822277721605295136596266457099930734510177047010645453785993320774121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G027082F02AtanPositive.hi) = N3.frac (1700555939649) 1099511627776 := root129_rup_cert (1700555939649 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G027082F02AtanValue.lo = N3.frac (1700555939647) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G027082F02AtanValue.hi = N3.frac (1700555939649) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1700555939647 : Int) * 1099511627776 = (1700555939647 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G027082F02AtanPositive.lo) = q11EdgeS001G027082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1700555939649 : Int) * 1099511627776 = (1700555939649 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G027082F02AtanPositive.hi) = q11EdgeS001G027082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G027082F02 : EV := ⟨⟨((1688306207817 : Rat) / 549755813888), ((1688306207875 : Rat) / 549755813888)⟩, ⟨((436900767227 : Rat) / 274877906944), ((3495206137863 : Rat) / 2199023255552)⟩, ⟨((1700555939647 : Rat) / 1099511627776), ((1700555939649 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G027082F02AtU_exact : edge q11EdgeS001G027082F02U q11EdgeS001G027082Y = q11EdgeS001G027082F02 := by
  refine q11Edge082_exact q11EdgeS001G027082F02U q11EdgeS001G027082Y q11EdgeS001G027082F02LogArgument q11EdgeS001G027082F02AtanArgument q11EdgeS001G027082F02LogValue q11EdgeS001G027082F02AtanValue q11EdgeS001G027082F02
    q11EdgeS001G027082F02LogArgument_exact q11EdgeS001G027082F02AtanArgument_exact q11EdgeS001G027082F02LogValue_exact q11EdgeS001G027082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F02U = N3.frac (1535221718128173919229) (313339100403512605000) := rfl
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
  have hInt18 : (0 : Int) * 313339100403512605000 ≤ (1535221718128173919229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1535221718128173919229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G027082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62667820080702521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62667820080702520 rfl
  have hInt22 : (0 : Int) * 62667820080702521 ≤ (7416473577500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7416473577500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G027082F02LogValue.lo = N3.frac (436900767227) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G027082F02LogValue.hi = N3.frac (3495206137863) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (436900767227 : Int) * (274877906944 : Int) = (436900767227 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F02LogValue.lo) = N3.frac (436900767227) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3495206137863 : Int) * (2199023255552 : Int) = (3495206137863 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F02LogValue.hi) = N3.frac (3495206137863) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G027082F02AtanValue.lo = N3.frac (1700555939647) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G027082F02AtanValue.hi = N3.frac (1700555939649) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((436900767227 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (162022860283 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F02LogValue.lo) - (1 : Rat)) = N3.frac (162022860283) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86129996082633410687921029120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1535221718128173919229 : Int) * (162022860283 : Int) * (86129996082633410687921029120000 : Int) = (248741013939708331201164794081807 : Int) * 313339100403512605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F02LogValue.lo) - (1 : Rat))) = N3.frac (248741013939708331201164794081807) (86129996082633410687921029120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7416473577500000 : Int) * (1700555939647 : Int) * (2153249902065835267198025728 : Int) = (394129006045395630535703125 : Int) * 62667820080702521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G027082Y * q11EdgeS001G027082F02AtanValue.lo) = N3.frac (394129006045395630535703125) (2153249902065835267198025728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86129996082633410687921029120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86129996082633410687921029120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((248741013939708331201164794081807 : Int) * 2153249902065835267198025728 + (394129006045395630535703125 : Int) * 86129996082633410687921029120000) * (86129996082633410687921029120000 : Int) = (264506174181524156422592919081807 : Int) * 86129996082633410687921029120000 * 2153249902065835267198025728 := rfl
  have hBridge57 : ((q11EdgeS001G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F02AtanValue.lo)) = N3.frac (264506174181524156422592919081807) (86129996082633410687921029120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3495206137863 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1296182882311 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F02LogValue.hi) - (1 : Rat)) = N3.frac (1296182882311) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1535221718128173919229 : Int) * (1296182882311 : Int) * (689039968661067285503368232960000 : Int) = (1989928111589822070361342526858219 : Int) * 313339100403512605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F02LogValue.hi) - (1 : Rat))) = N3.frac (1989928111589822070361342526858219) (689039968661067285503368232960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7416473577500000 : Int) * (1700555939649 : Int) * (2153249902065835267198025728 : Int) = (394129006045859160134296875 : Int) * 62667820080702521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G027082Y * q11EdgeS001G027082F02AtanValue.hi) = N3.frac (394129006045859160134296875) (2153249902065835267198025728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1989928111589822070361342526858219 : Int) * 2153249902065835267198025728 + (394129006045859160134296875 : Int) * 689039968661067285503368232960000) * (689039968661067285503368232960000 : Int) = (2116049393524497001604317526858219 : Int) * 689039968661067285503368232960000 * 2153249902065835267198025728 := rfl
  have hBridge77 : ((q11EdgeS001G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F02AtanValue.hi)) = N3.frac (2116049393524497001604317526858219) (689039968661067285503368232960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86129996082633410687921029120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3376612415634 : Int) * 86129996082633410687921029120000 ≤ (264506174181524156422592919081807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2051793852965559938608615391232 rfl
  have hInt80 : (264506174181524156422592919081807 : Int) * 1099511627776 < ((3376612415634 : Int)+1) * 86129996082633410687921029120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84078202229667850749312413728767 rfl
  have hBridge81 : (rdn ((q11EdgeS001G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F02AtanValue.lo))) = N3.frac (3376612415634) 1099511627776 := root129_rdn_cert (3376612415634 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (689039968661067285503368232960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3376612415750 : Int)-1) * 689039968661067285503368232960000 < (2116049393524497001604317526858219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 275632057432350854075966967250943 rfl
  have hInt84 : (2116049393524497001604317526858219 : Int) * 1099511627776 ≤ (3376612415750 : Int) * 689039968661067285503368232960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 413407911228716431427401265709056 rfl
  have hBridge85 : (rup ((q11EdgeS001G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F02AtanValue.hi))) = N3.frac (3376612415750) 1099511627776 := root129_rup_cert (3376612415750 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G027082F02.g.lo = N3.frac (1688306207817) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3376612415634 : Int) * 549755813888 = (1688306207817 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F02AtanValue.lo))) = q11EdgeS001G027082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G027082F02.g.hi = N3.frac (1688306207875) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3376612415750 : Int) * 549755813888 = (1688306207875 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F02AtanValue.hi))) = q11EdgeS001G027082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G027082F02.l.lo = N3.frac (436900767227) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (436900767227 : Int) * 274877906944 = (436900767227 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F02LogValue.lo) = q11EdgeS001G027082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G027082F02.l.hi = N3.frac (3495206137863) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3495206137863 : Int) * 2199023255552 = (3495206137863 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F02LogValue.hi) = q11EdgeS001G027082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G027082F02.a.lo = N3.frac (1700555939647) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1700555939647 : Int) * 1099511627776 = (1700555939647 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G027082F02AtanValue.lo = q11EdgeS001G027082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G027082F02.a.hi = N3.frac (1700555939649) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1700555939649 : Int) * 1099511627776 = (1700555939649 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G027082F02AtanValue.hi = q11EdgeS001G027082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G027082F02_exact : edge (q11EdgeS001G027082X + frequencyEdge 2) q11EdgeS001G027082Y = q11EdgeS001G027082F02 := by
  rw [q11EdgeS001G027082F02U_exact]
  exact q11EdgeS001G027082F02AtU_exact

end Li2Lean.P0.Q11Data
end
