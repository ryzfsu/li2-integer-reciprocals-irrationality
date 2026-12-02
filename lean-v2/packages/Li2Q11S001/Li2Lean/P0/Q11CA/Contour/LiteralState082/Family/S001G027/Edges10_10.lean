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
def q11EdgeS001G027082F01U : Rat := ((1221882617724661314229 : Rat) / 313339100403512605000)
def q11EdgeS001G027082F01LogArgument : Rat := ((1494372233505814706875369984926101477864441 : Rat) / 98181391841682553141533422393886025000000)
def q11EdgeS001G027082F01AtanArgument : Rat := ((1221882617724661314229 : Rat) / 37082367887500000000)
theorem q11EdgeS001G027082F01U_exact : q11EdgeS001G027082X + frequencyEdge 1 = q11EdgeS001G027082F01U := by
  have hBridge1 : q11EdgeS001G027082X = N3.frac (751873967119392406729) (313339100403512605000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751873967119392406729 : Int) * 2 + (3 : Int) * 313339100403512605000) * (313339100403512605000 : Int) = (1221882617724661314229 : Int) * 313339100403512605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G027082X + frequencyEdge 1) = N3.frac (1221882617724661314229) (313339100403512605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G027082F01U = N3.frac (1221882617724661314229) (313339100403512605000) := rfl
  have hInt9 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1221882617724661314229 : Int) * 313339100403512605000 = (1221882617724661314229 : Int) * 313339100403512605000 := rfl
  have hBridge12 : (q11EdgeS001G027082X + frequencyEdge 1) = q11EdgeS001G027082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G027082F01LogArgument_exact : q11EdgeS001G027082F01U ^ 2 + q11EdgeS001G027082Y ^ 2 = q11EdgeS001G027082F01LogArgument := by
  have hBridge1 : q11EdgeS001G027082F01U = N3.frac (1221882617724661314229) (313339100403512605000) := rfl
  have hInt2 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1221882617724661314229 : Int) * (1221882617724661314229 : Int) * (98181391841682553141533422393886025000000 : Int) = (1492997131497670815662713734926101477864441 : Int) * 313339100403512605000 * 313339100403512605000 := rfl
  have hBridge6 : (q11EdgeS001G027082F01U * q11EdgeS001G027082F01U) = N3.frac (1492997131497670815662713734926101477864441) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F01U ^ 2) = (q11EdgeS001G027082F01U * q11EdgeS001G027082F01U) := pow_two q11EdgeS001G027082F01U
  have hBridge8 : (q11EdgeS001G027082F01U ^ 2) = N3.frac (1492997131497670815662713734926101477864441) (98181391841682553141533422393886025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1492997131497670815662713734926101477864441 : Int) * 3927255673667302125661336895755441 + (55004080325755648506250000000000 : Int) * 98181391841682553141533422393886025000000) * (98181391841682553141533422393886025000000 : Int) = (1494372233505814706875369984926101477864441 : Int) * 98181391841682553141533422393886025000000 * 3927255673667302125661336895755441 := rfl
  have hBridge21 : ((q11EdgeS001G027082F01U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = N3.frac (1494372233505814706875369984926101477864441) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G027082F01LogArgument = N3.frac (1494372233505814706875369984926101477864441) (98181391841682553141533422393886025000000) := rfl
  have hInt23 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1494372233505814706875369984926101477864441 : Int) * 98181391841682553141533422393886025000000 = (1494372233505814706875369984926101477864441 : Int) * 98181391841682553141533422393886025000000 := rfl
  have hBridge26 : ((q11EdgeS001G027082F01U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = q11EdgeS001G027082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G027082F01AtanArgument_exact : q11EdgeS001G027082F01U / q11EdgeS001G027082Y = q11EdgeS001G027082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G027082F01U = N3.frac (1221882617724661314229) (313339100403512605000) := rfl
  have hBridge2 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7416473577500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1221882617724661314229 : Int) * 62667820080702521 * (37082367887500000000 : Int) = (1221882617724661314229 : Int) * 313339100403512605000 * (7416473577500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G027082F01U / q11EdgeS001G027082Y) = N3.frac (1221882617724661314229) (37082367887500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G027082F01AtanArgument = N3.frac (1221882617724661314229) (37082367887500000000) := rfl
  have hInt10 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1221882617724661314229 : Int) * 37082367887500000000 = (1221882617724661314229 : Int) * 37082367887500000000 := rfl
  have hBridge13 : (q11EdgeS001G027082F01U / q11EdgeS001G027082Y) = q11EdgeS001G027082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G027082F01LogK : Int := 4
def q11EdgeS001G027082F01LogDown : Rat := ((1045946446765 : Rat) / 1099511627776)
def q11EdgeS001G027082F01LogUp : Rat := ((522973223383 : Rat) / 549755813888)
def q11EdgeS001G027082F01LogY : Rat := ((-53565181011 : Rat) / 2145458074541)
theorem q11EdgeS001G027082F01LogK_exact : logRed q11EdgeS001G027082F01LogArgument = q11EdgeS001G027082F01LogK := by
  have hBridge1 : q11EdgeS001G027082F01LogArgument = N3.frac (1494372233505814706875369984926101477864441) (98181391841682553141533422393886025000000) := rfl
  have hInt2 : (98181391841682553141533422393886025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-32654122800270788079651246021692449174839 : Int) * 1494372233505814706875369984926101477864441 + (497012860653876381120101117790515998703614 : Int) * 98181391841682553141533422393886025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G027082F01LogArgument.num = (1494372233505814706875369984926101477864441 : Int) ∧ q11EdgeS001G027082F01LogArgument.den = (98181391841682553141533422393886025000000 : Nat) := N3.canonical hInt2 (-32654122800270788079651246021692449174839) (497012860653876381120101117790515998703614) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1494372233505814706875369984926101477864441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1494372233505814706875369984926101477864441 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1494372233505814706875369984926101477864441 = 140 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1494372233505814706875369984926101477864441 : Int) * 1 * (1570902269466920850264534758302176400000000 : Int) = (1494372233505814706875369984926101477864441 : Int) * 98181391841682553141533422393886025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G027082F01LogArgument / pow2z (4 : Int)) = N3.frac (1494372233505814706875369984926101477864441) (1570902269466920850264534758302176400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1570902269466920850264534758302176400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570902269466920850264534758302176399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1494372233505814706875369984926101477864441 : Int) * 3 ≤ (4 : Int) * 1570902269466920850264534758302176400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1800492377350239280432029078430401166406677 rfl
  have hBridge42 : (q11EdgeS001G027082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1570902269466920850264534758302176400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570902269466920850264534758302176399999999 rfl
  have hInt45 : (2 : Int) * 1570902269466920850264534758302176400000000 ≤ (1494372233505814706875369984926101477864441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1341312161583602420097040438173951633593323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G027082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G027082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G027082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1494372233505814706875369984926101477864441 : Int) - (Nat.log2 98181391841682553141533422393886025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G027082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G027082F01LogDown_exact : rdn (q11EdgeS001G027082F01LogArgument / pow2z q11EdgeS001G027082F01LogK) = q11EdgeS001G027082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G027082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G027082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F01LogArgument = N3.frac (1494372233505814706875369984926101477864441) (98181391841682553141533422393886025000000) := rfl
  have hInt10 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1570902269466920850264534758302176400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1494372233505814706875369984926101477864441 : Int) * 1 * (1570902269466920850264534758302176400000000 : Int) = (1494372233505814706875369984926101477864441 : Int) * 98181391841682553141533422393886025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F01LogArgument / pow2z q11EdgeS001G027082F01LogK) = N3.frac (1494372233505814706875369984926101477864441) (1570902269466920850264534758302176400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1570902269466920850264534758302176400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1045946446765 : Int) * 1570902269466920850264534758302176400000000 ≤ (1494372233505814706875369984926101477864441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1234681477895610146350929250251410178313216 rfl
  have hInt18 : (1494372233505814706875369984926101477864441 : Int) * 1099511627776 < ((1045946446765 : Int)+1) * 1570902269466920850264534758302176400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 336220791571310703913605508050766221686783 rfl
  have hBridge19 : (rdn (q11EdgeS001G027082F01LogArgument / pow2z q11EdgeS001G027082F01LogK)) = N3.frac (1045946446765) 1099511627776 := root129_rdn_cert (1045946446765 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082F01LogDown = N3.frac (1045946446765) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1045946446765 : Int) * 1099511627776 = (1045946446765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G027082F01LogArgument / pow2z q11EdgeS001G027082F01LogK)) = q11EdgeS001G027082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082F01LogUp_exact : rup (q11EdgeS001G027082F01LogArgument / pow2z q11EdgeS001G027082F01LogK) = q11EdgeS001G027082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G027082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G027082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F01LogArgument = N3.frac (1494372233505814706875369984926101477864441) (98181391841682553141533422393886025000000) := rfl
  have hInt10 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1570902269466920850264534758302176400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1494372233505814706875369984926101477864441 : Int) * 1 * (1570902269466920850264534758302176400000000 : Int) = (1494372233505814706875369984926101477864441 : Int) * 98181391841682553141533422393886025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F01LogArgument / pow2z q11EdgeS001G027082F01LogK) = N3.frac (1494372233505814706875369984926101477864441) (1570902269466920850264534758302176400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1570902269466920850264534758302176400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1045946446766 : Int)-1) * 1570902269466920850264534758302176400000000 < (1494372233505814706875369984926101477864441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1234681477895610146350929250251410178313215 rfl
  have hInt18 : (1494372233505814706875369984926101477864441 : Int) * 1099511627776 ≤ (1045946446766 : Int) * 1570902269466920850264534758302176400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336220791571310703913605508050766221686784 rfl
  have hBridge19 : (rup (q11EdgeS001G027082F01LogArgument / pow2z q11EdgeS001G027082F01LogK)) = N3.frac (1045946446766) 1099511627776 := root129_rup_cert (1045946446766 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082F01LogUp = N3.frac (522973223383) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1045946446766 : Int) * 549755813888 = (522973223383 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G027082F01LogArgument / pow2z q11EdgeS001G027082F01LogK)) = q11EdgeS001G027082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082F01LogY_exact : logCoordinate q11EdgeS001G027082F01LogDown = q11EdgeS001G027082F01LogY := by
  have hBridge1 : q11EdgeS001G027082F01LogDown = N3.frac (1045946446765) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1045946446765 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-53565181011 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G027082F01LogDown - (1 : Rat)) = N3.frac (-53565181011) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1045946446765 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2145458074541 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G027082F01LogDown + (1 : Rat)) = N3.frac (2145458074541) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-53565181011 : Int) * 1099511627776 * (2145458074541 : Int) = (-53565181011 : Int) * 1099511627776 * (2145458074541 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G027082F01LogDown - (1 : Rat)) / (q11EdgeS001G027082F01LogDown + (1 : Rat))) = N3.frac (-53565181011) (2145458074541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G027082F01LogDown = ((q11EdgeS001G027082F01LogDown - (1 : Rat)) / (q11EdgeS001G027082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G027082F01LogDown = N3.frac (-53565181011) (2145458074541) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G027082F01LogY = N3.frac (-53565181011) (2145458074541) := rfl
  have hInt23 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-53565181011 : Int) * 2145458074541 = (-53565181011 : Int) * 2145458074541 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G027082F01LogDown = q11EdgeS001G027082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G027082F01LogH0 : Rat := ((795703582697003715892251300097604454755530400729469099904922837430120513968182366340717971664531763900703261557426896738731372 : Rat) / 795538223880296864963909308979151931973275059155149075561411551569186782614756105544131531349868983858702555834310297653749385)
def q11EdgeS001G027082F01LogH1 : Rat := ((172895407227600150477904353804326172816366169605703580936531710483022647607516009171097027754426799041 : Rat) / 518492217095666144186381007097584403922199702539510005043058805689559613654982023557553240349847414755)
def q11EdgeS001G027082F01LogH2 : Rat := ((7512843386327347253863726053004476121635305077758831648785610585180271759712 : Rat) / 37547491066630851994243586078155150627677980836469981976233861504929374977785)
def q11EdgeS001G027082F01LogH3 : Rat := ((233175772865128252367168076066457334494360236409511 : Rat) / 1631439052214665543870204354828648126233992878349597)
def q11EdgeS001G027082F01LogH4 : Rat := ((50658716903295596990806580 : Rat) / 455696044611704336123707419)
def q11EdgeS001G027082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082F01LogP1 : Rat := ((2869228616741194982121 : Rat) / 4602990349613175112360681)
def q11EdgeS001G027082F01LogP2 : Rat := ((8232472855126591162023733150593349509658641 : Rat) / 21187520158632020050262394218553871769272634783761)
def q11EdgeS001G027082F01LogP3 : Rat := ((23620846702474305235278359186358133299133853839223796532808157561 : Rat) / 97525950822417797387645678125078313318644106068753199938269770142673701241)
def q11EdgeS001G027082F01LogP4 : Rat := ((67773609310396167635102605378349273021808274167616831781244057591910449709348345966881 : Rat) / 448911010472438220074788750733839310755151257609965372331652645618666332168815604811734407229305121)
def q11EdgeS001G027082F01LogP5 : Rat := ((194457979293226169616464168057442035442375200165192325684760325911939366265464717046996670402179285253134601 : Rat) / 2066333049039732116789374828517277745385130023779607988471198835244640993804561313101640341168490867165461183985221552347401)
def q11EdgeS001G027082F01LogP6 : Rat := ((557944398941791259309157294734330292323122032083402882810519644290465064592246450289153055066058055046210406101575875547401468721 : Rat) / 9511311083816654650646359505031581052262003865553750913885109376844898391917347272256393294026019207007779154256239402563781635239354165806124940081)
theorem q11EdgeS001G027082F01LogH6_exact : hsum (q11EdgeS001G027082F01LogY ^ 2) 6 0 = q11EdgeS001G027082F01LogH6 := by
  have hBridge1 : q11EdgeS001G027082F01LogY = N3.frac (-53565181011) (2145458074541) := rfl
  have hInt2 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53565181011 : Int) * (-53565181011 : Int) * (4602990349613175112360681 : Int) = (2869228616741194982121 : Int) * 2145458074541 * 2145458074541 := rfl
  have hBridge6 : (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) = N3.frac (2869228616741194982121) (4602990349613175112360681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F01LogY ^ 2) = (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) := pow_two q11EdgeS001G027082F01LogY
  have hBridge8 : (q11EdgeS001G027082F01LogY ^ 2) = N3.frac (2869228616741194982121) (4602990349613175112360681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G027082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G027082F01LogH5_exact : hsum (q11EdgeS001G027082F01LogY ^ 2) 5 1 = q11EdgeS001G027082F01LogH5 := by
  have hBridge1 : q11EdgeS001G027082F01LogY = N3.frac (-53565181011) (2145458074541) := rfl
  have hInt2 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53565181011 : Int) * (-53565181011 : Int) * (4602990349613175112360681 : Int) = (2869228616741194982121 : Int) * 2145458074541 * 2145458074541 := rfl
  have hBridge6 : (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) = N3.frac (2869228616741194982121) (4602990349613175112360681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F01LogY ^ 2) = (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) := pow_two q11EdgeS001G027082F01LogY
  have hBridge8 : (q11EdgeS001G027082F01LogY ^ 2) = N3.frac (2869228616741194982121) (4602990349613175112360681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2869228616741194982121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4602990349613175112360681 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G027082F01LogY ^ 2) * q11EdgeS001G027082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082F01LogY ^ 2) * q11EdgeS001G027082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082F01LogY ^ 2) * q11EdgeS001G027082F01LogH6)) = q11EdgeS001G027082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F01LogY ^ 2) 5 0 q11EdgeS001G027082F01LogH6 q11EdgeS001G027082F01LogH5 q11EdgeS001G027082F01LogH6_exact hBridge32
theorem q11EdgeS001G027082F01LogH4_exact : hsum (q11EdgeS001G027082F01LogY ^ 2) 4 2 = q11EdgeS001G027082F01LogH4 := by
  have hBridge1 : q11EdgeS001G027082F01LogY = N3.frac (-53565181011) (2145458074541) := rfl
  have hInt2 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53565181011 : Int) * (-53565181011 : Int) * (4602990349613175112360681 : Int) = (2869228616741194982121 : Int) * 2145458074541 * 2145458074541 := rfl
  have hBridge6 : (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) = N3.frac (2869228616741194982121) (4602990349613175112360681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F01LogY ^ 2) = (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) := pow_two q11EdgeS001G027082F01LogY
  have hBridge8 : (q11EdgeS001G027082F01LogY ^ 2) = N3.frac (2869228616741194982121) (4602990349613175112360681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F01LogH4 = N3.frac (50658716903295596990806580) (455696044611704336123707419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50632893845744926235967491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2869228616741194982121 : Int) * (1 : Int) * (50632893845744926235967491 : Int) = (2869228616741194982121 : Int) * 4602990349613175112360681 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G027082F01LogY ^ 2) * q11EdgeS001G027082F01LogH5) = N3.frac (2869228616741194982121) (50632893845744926235967491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50632893845744926235967491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (455696044611704336123707419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50632893845744926235967491 + (2869228616741194982121 : Int) * 9) * (455696044611704336123707419 : Int) = (50658716903295596990806580 : Int) * 9 * 50632893845744926235967491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082F01LogY ^ 2) * q11EdgeS001G027082F01LogH5)) = N3.frac (50658716903295596990806580) (455696044611704336123707419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (455696044611704336123707419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (455696044611704336123707419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50658716903295596990806580 : Int) * 455696044611704336123707419 = (50658716903295596990806580 : Int) * 455696044611704336123707419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082F01LogY ^ 2) * q11EdgeS001G027082F01LogH5)) = q11EdgeS001G027082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F01LogY ^ 2) 4 1 q11EdgeS001G027082F01LogH5 q11EdgeS001G027082F01LogH4 q11EdgeS001G027082F01LogH5_exact hBridge32
theorem q11EdgeS001G027082F01LogH3_exact : hsum (q11EdgeS001G027082F01LogY ^ 2) 3 3 = q11EdgeS001G027082F01LogH3 := by
  have hBridge1 : q11EdgeS001G027082F01LogY = N3.frac (-53565181011) (2145458074541) := rfl
  have hInt2 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53565181011 : Int) * (-53565181011 : Int) * (4602990349613175112360681 : Int) = (2869228616741194982121 : Int) * 2145458074541 * 2145458074541 := rfl
  have hBridge6 : (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) = N3.frac (2869228616741194982121) (4602990349613175112360681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F01LogY ^ 2) = (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) := pow_two q11EdgeS001G027082F01LogY
  have hBridge8 : (q11EdgeS001G027082F01LogY ^ 2) = N3.frac (2869228616741194982121) (4602990349613175112360681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F01LogH3 = N3.frac (233175772865128252367168076066457334494360236409511) (1631439052214665543870204354828648126233992878349597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F01LogH4 = N3.frac (50658716903295596990806580) (455696044611704336123707419) := rfl
  have hInt19 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (455696044611704336123707419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (233062721744952220552886336404092589461998982621371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2869228616741194982121 : Int) * (50658716903295596990806580 : Int) * (233062721744952220552886336404092589461998982621371 : Int) = (16150160025147402040248523194963576051607684020 : Int) * 4602990349613175112360681 * 455696044611704336123707419 := rfl
  have hBridge23 : ((q11EdgeS001G027082F01LogY ^ 2) * q11EdgeS001G027082F01LogH4) = N3.frac (16150160025147402040248523194963576051607684020) (233062721744952220552886336404092589461998982621371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (233062721744952220552886336404092589461998982621371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1631439052214665543870204354828648126233992878349597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 233062721744952220552886336404092589461998982621371 + (16150160025147402040248523194963576051607684020 : Int) * 7) * (1631439052214665543870204354828648126233992878349597 : Int) = (233175772865128252367168076066457334494360236409511 : Int) * 7 * 233062721744952220552886336404092589461998982621371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082F01LogY ^ 2) * q11EdgeS001G027082F01LogH4)) = N3.frac (233175772865128252367168076066457334494360236409511) (1631439052214665543870204354828648126233992878349597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1631439052214665543870204354828648126233992878349597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1631439052214665543870204354828648126233992878349597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (233175772865128252367168076066457334494360236409511 : Int) * 1631439052214665543870204354828648126233992878349597 = (233175772865128252367168076066457334494360236409511 : Int) * 1631439052214665543870204354828648126233992878349597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082F01LogY ^ 2) * q11EdgeS001G027082F01LogH4)) = q11EdgeS001G027082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F01LogY ^ 2) 3 2 q11EdgeS001G027082F01LogH4 q11EdgeS001G027082F01LogH3 q11EdgeS001G027082F01LogH4_exact hBridge32
theorem q11EdgeS001G027082F01LogH2_exact : hsum (q11EdgeS001G027082F01LogY ^ 2) 2 4 = q11EdgeS001G027082F01LogH2 := by
  have hBridge1 : q11EdgeS001G027082F01LogY = N3.frac (-53565181011) (2145458074541) := rfl
  have hInt2 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53565181011 : Int) * (-53565181011 : Int) * (4602990349613175112360681 : Int) = (2869228616741194982121 : Int) * 2145458074541 * 2145458074541 := rfl
  have hBridge6 : (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) = N3.frac (2869228616741194982121) (4602990349613175112360681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F01LogY ^ 2) = (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) := pow_two q11EdgeS001G027082F01LogY
  have hBridge8 : (q11EdgeS001G027082F01LogY ^ 2) = N3.frac (2869228616741194982121) (4602990349613175112360681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F01LogH2 = N3.frac (7512843386327347253863726053004476121635305077758831648785610585180271759712) (37547491066630851994243586078155150627677980836469981976233861504929374977785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F01LogH3 = N3.frac (233175772865128252367168076066457334494360236409511) (1631439052214665543870204354828648126233992878349597) := rfl
  have hInt19 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1631439052214665543870204354828648126233992878349597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7509498213326170398848717215631030125535596167293996395246772300985874995557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2869228616741194982121 : Int) * (233175772865128252367168076066457334494360236409511 : Int) * (7509498213326170398848717215631030125535596167293996395246772300985874995557 : Int) = (669034600235371003001767474689199219941782092967050707767656838879352831 : Int) * 4602990349613175112360681 * 1631439052214665543870204354828648126233992878349597 := rfl
  have hBridge23 : ((q11EdgeS001G027082F01LogY ^ 2) * q11EdgeS001G027082F01LogH3) = N3.frac (669034600235371003001767474689199219941782092967050707767656838879352831) (7509498213326170398848717215631030125535596167293996395246772300985874995557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7509498213326170398848717215631030125535596167293996395246772300985874995557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37547491066630851994243586078155150627677980836469981976233861504929374977785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7509498213326170398848717215631030125535596167293996395246772300985874995557 + (669034600235371003001767474689199219941782092967050707767656838879352831 : Int) * 5) * (37547491066630851994243586078155150627677980836469981976233861504929374977785 : Int) = (7512843386327347253863726053004476121635305077758831648785610585180271759712 : Int) * 5 * 7509498213326170398848717215631030125535596167293996395246772300985874995557 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082F01LogY ^ 2) * q11EdgeS001G027082F01LogH3)) = N3.frac (7512843386327347253863726053004476121635305077758831648785610585180271759712) (37547491066630851994243586078155150627677980836469981976233861504929374977785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37547491066630851994243586078155150627677980836469981976233861504929374977785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37547491066630851994243586078155150627677980836469981976233861504929374977785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7512843386327347253863726053004476121635305077758831648785610585180271759712 : Int) * 37547491066630851994243586078155150627677980836469981976233861504929374977785 = (7512843386327347253863726053004476121635305077758831648785610585180271759712 : Int) * 37547491066630851994243586078155150627677980836469981976233861504929374977785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082F01LogY ^ 2) * q11EdgeS001G027082F01LogH3)) = q11EdgeS001G027082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F01LogY ^ 2) 2 3 q11EdgeS001G027082F01LogH3 q11EdgeS001G027082F01LogH2 q11EdgeS001G027082F01LogH3_exact hBridge32
theorem q11EdgeS001G027082F01LogH1_exact : hsum (q11EdgeS001G027082F01LogY ^ 2) 1 5 = q11EdgeS001G027082F01LogH1 := by
  have hBridge1 : q11EdgeS001G027082F01LogY = N3.frac (-53565181011) (2145458074541) := rfl
  have hInt2 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53565181011 : Int) * (-53565181011 : Int) * (4602990349613175112360681 : Int) = (2869228616741194982121 : Int) * 2145458074541 * 2145458074541 := rfl
  have hBridge6 : (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) = N3.frac (2869228616741194982121) (4602990349613175112360681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F01LogY ^ 2) = (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) := pow_two q11EdgeS001G027082F01LogY
  have hBridge8 : (q11EdgeS001G027082F01LogY ^ 2) = N3.frac (2869228616741194982121) (4602990349613175112360681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F01LogH1 = N3.frac (172895407227600150477904353804326172816366169605703580936531710483022647607516009171097027754426799041) (518492217095666144186381007097584403922199702539510005043058805689559613654982023557553240349847414755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F01LogH2 = N3.frac (7512843386327347253863726053004476121635305077758831648785610585180271759712) (37547491066630851994243586078155150627677980836469981976233861504929374977785) := rfl
  have hInt19 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37547491066630851994243586078155150627677980836469981976233861504929374977785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172830739031888714728793669032528134640733234179836668347686268563186537884994007852517746783282471585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2869228616741194982121 : Int) * (7512843386327347253863726053004476121635305077758831648785610585180271759712 : Int) * (172830739031888714728793669032528134640733234179836668347686268563186537884994007852517746783282471585 : Int) = (21556065237145249703561590599346058544311808622304196281813973278703240840667106193093657048109152 : Int) * 4602990349613175112360681 * 37547491066630851994243586078155150627677980836469981976233861504929374977785 := rfl
  have hBridge23 : ((q11EdgeS001G027082F01LogY ^ 2) * q11EdgeS001G027082F01LogH2) = N3.frac (21556065237145249703561590599346058544311808622304196281813973278703240840667106193093657048109152) (172830739031888714728793669032528134640733234179836668347686268563186537884994007852517746783282471585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (172830739031888714728793669032528134640733234179836668347686268563186537884994007852517746783282471585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (518492217095666144186381007097584403922199702539510005043058805689559613654982023557553240349847414755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 172830739031888714728793669032528134640733234179836668347686268563186537884994007852517746783282471585 + (21556065237145249703561590599346058544311808622304196281813973278703240840667106193093657048109152 : Int) * 3) * (518492217095666144186381007097584403922199702539510005043058805689559613654982023557553240349847414755 : Int) = (172895407227600150477904353804326172816366169605703580936531710483022647607516009171097027754426799041 : Int) * 3 * 172830739031888714728793669032528134640733234179836668347686268563186537884994007852517746783282471585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082F01LogY ^ 2) * q11EdgeS001G027082F01LogH2)) = N3.frac (172895407227600150477904353804326172816366169605703580936531710483022647607516009171097027754426799041) (518492217095666144186381007097584403922199702539510005043058805689559613654982023557553240349847414755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (518492217095666144186381007097584403922199702539510005043058805689559613654982023557553240349847414755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (518492217095666144186381007097584403922199702539510005043058805689559613654982023557553240349847414755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (172895407227600150477904353804326172816366169605703580936531710483022647607516009171097027754426799041 : Int) * 518492217095666144186381007097584403922199702539510005043058805689559613654982023557553240349847414755 = (172895407227600150477904353804326172816366169605703580936531710483022647607516009171097027754426799041 : Int) * 518492217095666144186381007097584403922199702539510005043058805689559613654982023557553240349847414755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082F01LogY ^ 2) * q11EdgeS001G027082F01LogH2)) = q11EdgeS001G027082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F01LogY ^ 2) 1 4 q11EdgeS001G027082F01LogH2 q11EdgeS001G027082F01LogH1 q11EdgeS001G027082F01LogH2_exact hBridge32
theorem q11EdgeS001G027082F01LogH0_exact : hsum (q11EdgeS001G027082F01LogY ^ 2) 0 6 = q11EdgeS001G027082F01LogH0 := by
  have hBridge1 : q11EdgeS001G027082F01LogY = N3.frac (-53565181011) (2145458074541) := rfl
  have hInt2 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53565181011 : Int) * (-53565181011 : Int) * (4602990349613175112360681 : Int) = (2869228616741194982121 : Int) * 2145458074541 * 2145458074541 := rfl
  have hBridge6 : (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) = N3.frac (2869228616741194982121) (4602990349613175112360681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F01LogY ^ 2) = (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) := pow_two q11EdgeS001G027082F01LogY
  have hBridge8 : (q11EdgeS001G027082F01LogY ^ 2) = N3.frac (2869228616741194982121) (4602990349613175112360681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F01LogH0 = N3.frac (795703582697003715892251300097604454755530400729469099904922837430120513968182366340717971664531763900703261557426896738731372) (795538223880296864963909308979151931973275059155149075561411551569186782614756105544131531349868983858702555834310297653749385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F01LogH1 = N3.frac (172895407227600150477904353804326172816366169605703580936531710483022647607516009171097027754426799041) (518492217095666144186381007097584403922199702539510005043058805689559613654982023557553240349847414755) := rfl
  have hInt19 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (518492217095666144186381007097584403922199702539510005043058805689559613654982023557553240349847414755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (795538223880296864963909308979151931973275059155149075561411551569186782614756105544131531349868983858702555834310297653749385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2869228616741194982121 : Int) * (172895407227600150477904353804326172816366169605703580936531710483022647607516009171097027754426799041 : Int) * (795538223880296864963909308979151931973275059155149075561411551569186782614756105544131531349868983858702555834310297653749385 : Int) = (165358816706850928341991118452522782255341574320024343511285860933731353426260796586440314662780042000705723116599084981987 : Int) * 4602990349613175112360681 * 518492217095666144186381007097584403922199702539510005043058805689559613654982023557553240349847414755 := rfl
  have hBridge23 : ((q11EdgeS001G027082F01LogY ^ 2) * q11EdgeS001G027082F01LogH1) = N3.frac (165358816706850928341991118452522782255341574320024343511285860933731353426260796586440314662780042000705723116599084981987) (795538223880296864963909308979151931973275059155149075561411551569186782614756105544131531349868983858702555834310297653749385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (795538223880296864963909308979151931973275059155149075561411551569186782614756105544131531349868983858702555834310297653749385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (795538223880296864963909308979151931973275059155149075561411551569186782614756105544131531349868983858702555834310297653749385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 795538223880296864963909308979151931973275059155149075561411551569186782614756105544131531349868983858702555834310297653749385 + (165358816706850928341991118452522782255341574320024343511285860933731353426260796586440314662780042000705723116599084981987 : Int) * 1) * (795538223880296864963909308979151931973275059155149075561411551569186782614756105544131531349868983858702555834310297653749385 : Int) = (795703582697003715892251300097604454755530400729469099904922837430120513968182366340717971664531763900703261557426896738731372 : Int) * 1 * 795538223880296864963909308979151931973275059155149075561411551569186782614756105544131531349868983858702555834310297653749385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082F01LogY ^ 2) * q11EdgeS001G027082F01LogH1)) = N3.frac (795703582697003715892251300097604454755530400729469099904922837430120513968182366340717971664531763900703261557426896738731372) (795538223880296864963909308979151931973275059155149075561411551569186782614756105544131531349868983858702555834310297653749385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (795538223880296864963909308979151931973275059155149075561411551569186782614756105544131531349868983858702555834310297653749385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (795538223880296864963909308979151931973275059155149075561411551569186782614756105544131531349868983858702555834310297653749385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (795703582697003715892251300097604454755530400729469099904922837430120513968182366340717971664531763900703261557426896738731372 : Int) * 795538223880296864963909308979151931973275059155149075561411551569186782614756105544131531349868983858702555834310297653749385 = (795703582697003715892251300097604454755530400729469099904922837430120513968182366340717971664531763900703261557426896738731372 : Int) * 795538223880296864963909308979151931973275059155149075561411551569186782614756105544131531349868983858702555834310297653749385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082F01LogY ^ 2) * q11EdgeS001G027082F01LogH1)) = q11EdgeS001G027082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F01LogY ^ 2) 0 5 q11EdgeS001G027082F01LogH1 q11EdgeS001G027082F01LogH0 q11EdgeS001G027082F01LogH1_exact hBridge32
theorem q11EdgeS001G027082F01LogP0_exact : (q11EdgeS001G027082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G027082F01LogP0 := by
  have hBridge1 : q11EdgeS001G027082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G027082F01LogP1_exact : (q11EdgeS001G027082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G027082F01LogP1 := by
  have hBridge1 : q11EdgeS001G027082F01LogP1 = N3.frac (2869228616741194982121) (4602990349613175112360681) := rfl
  have hBridge2 : q11EdgeS001G027082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082F01LogY = N3.frac (-53565181011) (2145458074541) := rfl
  have hInt4 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53565181011 : Int) * (-53565181011 : Int) * (4602990349613175112360681 : Int) = (2869228616741194982121 : Int) * 2145458074541 * 2145458074541 := rfl
  have hBridge8 : (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) = N3.frac (2869228616741194982121) (4602990349613175112360681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F01LogY ^ 2) = (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) := pow_two q11EdgeS001G027082F01LogY
  have hBridge10 : (q11EdgeS001G027082F01LogY ^ 2) = N3.frac (2869228616741194982121) (4602990349613175112360681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2869228616741194982121 : Int) * (4602990349613175112360681 : Int) = (2869228616741194982121 : Int) * 1 * 4602990349613175112360681 := rfl
  have hBridge15 : (q11EdgeS001G027082F01LogP0 * (q11EdgeS001G027082F01LogY ^ 2)) = N3.frac (2869228616741194982121) (4602990349613175112360681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2869228616741194982121 : Int) * 4602990349613175112360681 = (2869228616741194982121 : Int) * 4602990349613175112360681 := rfl
  have hBridge19 : (q11EdgeS001G027082F01LogP0 * (q11EdgeS001G027082F01LogY ^ 2)) = q11EdgeS001G027082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F01LogY ^ 2) 0 q11EdgeS001G027082F01LogP0 q11EdgeS001G027082F01LogP1 q11EdgeS001G027082F01LogP0_exact hBridge19
theorem q11EdgeS001G027082F01LogP2_exact : (q11EdgeS001G027082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G027082F01LogP2 := by
  have hBridge1 : q11EdgeS001G027082F01LogP2 = N3.frac (8232472855126591162023733150593349509658641) (21187520158632020050262394218553871769272634783761) := rfl
  have hBridge2 : q11EdgeS001G027082F01LogP1 = N3.frac (2869228616741194982121) (4602990349613175112360681) := rfl
  have hBridge3 : q11EdgeS001G027082F01LogY = N3.frac (-53565181011) (2145458074541) := rfl
  have hInt4 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53565181011 : Int) * (-53565181011 : Int) * (4602990349613175112360681 : Int) = (2869228616741194982121 : Int) * 2145458074541 * 2145458074541 := rfl
  have hBridge8 : (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) = N3.frac (2869228616741194982121) (4602990349613175112360681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F01LogY ^ 2) = (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) := pow_two q11EdgeS001G027082F01LogY
  have hBridge10 : (q11EdgeS001G027082F01LogY ^ 2) = N3.frac (2869228616741194982121) (4602990349613175112360681) := hBridge9.trans hBridge8
  have hInt11 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21187520158632020050262394218553871769272634783761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2869228616741194982121 : Int) * (2869228616741194982121 : Int) * (21187520158632020050262394218553871769272634783761 : Int) = (8232472855126591162023733150593349509658641 : Int) * 4602990349613175112360681 * 4602990349613175112360681 := rfl
  have hBridge15 : (q11EdgeS001G027082F01LogP1 * (q11EdgeS001G027082F01LogY ^ 2)) = N3.frac (8232472855126591162023733150593349509658641) (21187520158632020050262394218553871769272634783761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21187520158632020050262394218553871769272634783761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21187520158632020050262394218553871769272634783761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8232472855126591162023733150593349509658641 : Int) * 21187520158632020050262394218553871769272634783761 = (8232472855126591162023733150593349509658641 : Int) * 21187520158632020050262394218553871769272634783761 := rfl
  have hBridge19 : (q11EdgeS001G027082F01LogP1 * (q11EdgeS001G027082F01LogY ^ 2)) = q11EdgeS001G027082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F01LogY ^ 2) 1 q11EdgeS001G027082F01LogP1 q11EdgeS001G027082F01LogP2 q11EdgeS001G027082F01LogP1_exact hBridge19
theorem q11EdgeS001G027082F01LogP3_exact : (q11EdgeS001G027082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G027082F01LogP3 := by
  have hBridge1 : q11EdgeS001G027082F01LogP3 = N3.frac (23620846702474305235278359186358133299133853839223796532808157561) (97525950822417797387645678125078313318644106068753199938269770142673701241) := rfl
  have hBridge2 : q11EdgeS001G027082F01LogP2 = N3.frac (8232472855126591162023733150593349509658641) (21187520158632020050262394218553871769272634783761) := rfl
  have hBridge3 : q11EdgeS001G027082F01LogY = N3.frac (-53565181011) (2145458074541) := rfl
  have hInt4 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53565181011 : Int) * (-53565181011 : Int) * (4602990349613175112360681 : Int) = (2869228616741194982121 : Int) * 2145458074541 * 2145458074541 := rfl
  have hBridge8 : (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) = N3.frac (2869228616741194982121) (4602990349613175112360681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F01LogY ^ 2) = (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) := pow_two q11EdgeS001G027082F01LogY
  have hBridge10 : (q11EdgeS001G027082F01LogY ^ 2) = N3.frac (2869228616741194982121) (4602990349613175112360681) := hBridge9.trans hBridge8
  have hInt11 : (21187520158632020050262394218553871769272634783761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97525950822417797387645678125078313318644106068753199938269770142673701241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8232472855126591162023733150593349509658641 : Int) * (2869228616741194982121 : Int) * (97525950822417797387645678125078313318644106068753199938269770142673701241 : Int) = (23620846702474305235278359186358133299133853839223796532808157561 : Int) * 21187520158632020050262394218553871769272634783761 * 4602990349613175112360681 := rfl
  have hBridge15 : (q11EdgeS001G027082F01LogP2 * (q11EdgeS001G027082F01LogY ^ 2)) = N3.frac (23620846702474305235278359186358133299133853839223796532808157561) (97525950822417797387645678125078313318644106068753199938269770142673701241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97525950822417797387645678125078313318644106068753199938269770142673701241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97525950822417797387645678125078313318644106068753199938269770142673701241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23620846702474305235278359186358133299133853839223796532808157561 : Int) * 97525950822417797387645678125078313318644106068753199938269770142673701241 = (23620846702474305235278359186358133299133853839223796532808157561 : Int) * 97525950822417797387645678125078313318644106068753199938269770142673701241 := rfl
  have hBridge19 : (q11EdgeS001G027082F01LogP2 * (q11EdgeS001G027082F01LogY ^ 2)) = q11EdgeS001G027082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F01LogY ^ 2) 2 q11EdgeS001G027082F01LogP2 q11EdgeS001G027082F01LogP3 q11EdgeS001G027082F01LogP2_exact hBridge19
theorem q11EdgeS001G027082F01LogP4_exact : (q11EdgeS001G027082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G027082F01LogP4 := by
  have hBridge1 : q11EdgeS001G027082F01LogP4 = N3.frac (67773609310396167635102605378349273021808274167616831781244057591910449709348345966881) (448911010472438220074788750733839310755151257609965372331652645618666332168815604811734407229305121) := rfl
  have hBridge2 : q11EdgeS001G027082F01LogP3 = N3.frac (23620846702474305235278359186358133299133853839223796532808157561) (97525950822417797387645678125078313318644106068753199938269770142673701241) := rfl
  have hBridge3 : q11EdgeS001G027082F01LogY = N3.frac (-53565181011) (2145458074541) := rfl
  have hInt4 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53565181011 : Int) * (-53565181011 : Int) * (4602990349613175112360681 : Int) = (2869228616741194982121 : Int) * 2145458074541 * 2145458074541 := rfl
  have hBridge8 : (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) = N3.frac (2869228616741194982121) (4602990349613175112360681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F01LogY ^ 2) = (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) := pow_two q11EdgeS001G027082F01LogY
  have hBridge10 : (q11EdgeS001G027082F01LogY ^ 2) = N3.frac (2869228616741194982121) (4602990349613175112360681) := hBridge9.trans hBridge8
  have hInt11 : (97525950822417797387645678125078313318644106068753199938269770142673701241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (448911010472438220074788750733839310755151257609965372331652645618666332168815604811734407229305121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23620846702474305235278359186358133299133853839223796532808157561 : Int) * (2869228616741194982121 : Int) * (448911010472438220074788750733839310755151257609965372331652645618666332168815604811734407229305121 : Int) = (67773609310396167635102605378349273021808274167616831781244057591910449709348345966881 : Int) * 97525950822417797387645678125078313318644106068753199938269770142673701241 * 4602990349613175112360681 := rfl
  have hBridge15 : (q11EdgeS001G027082F01LogP3 * (q11EdgeS001G027082F01LogY ^ 2)) = N3.frac (67773609310396167635102605378349273021808274167616831781244057591910449709348345966881) (448911010472438220074788750733839310755151257609965372331652645618666332168815604811734407229305121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (448911010472438220074788750733839310755151257609965372331652645618666332168815604811734407229305121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (448911010472438220074788750733839310755151257609965372331652645618666332168815604811734407229305121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67773609310396167635102605378349273021808274167616831781244057591910449709348345966881 : Int) * 448911010472438220074788750733839310755151257609965372331652645618666332168815604811734407229305121 = (67773609310396167635102605378349273021808274167616831781244057591910449709348345966881 : Int) * 448911010472438220074788750733839310755151257609965372331652645618666332168815604811734407229305121 := rfl
  have hBridge19 : (q11EdgeS001G027082F01LogP3 * (q11EdgeS001G027082F01LogY ^ 2)) = q11EdgeS001G027082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F01LogY ^ 2) 3 q11EdgeS001G027082F01LogP3 q11EdgeS001G027082F01LogP4 q11EdgeS001G027082F01LogP3_exact hBridge19
theorem q11EdgeS001G027082F01LogP5_exact : (q11EdgeS001G027082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G027082F01LogP5 := by
  have hBridge1 : q11EdgeS001G027082F01LogP5 = N3.frac (194457979293226169616464168057442035442375200165192325684760325911939366265464717046996670402179285253134601) (2066333049039732116789374828517277745385130023779607988471198835244640993804561313101640341168490867165461183985221552347401) := rfl
  have hBridge2 : q11EdgeS001G027082F01LogP4 = N3.frac (67773609310396167635102605378349273021808274167616831781244057591910449709348345966881) (448911010472438220074788750733839310755151257609965372331652645618666332168815604811734407229305121) := rfl
  have hBridge3 : q11EdgeS001G027082F01LogY = N3.frac (-53565181011) (2145458074541) := rfl
  have hInt4 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53565181011 : Int) * (-53565181011 : Int) * (4602990349613175112360681 : Int) = (2869228616741194982121 : Int) * 2145458074541 * 2145458074541 := rfl
  have hBridge8 : (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) = N3.frac (2869228616741194982121) (4602990349613175112360681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F01LogY ^ 2) = (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) := pow_two q11EdgeS001G027082F01LogY
  have hBridge10 : (q11EdgeS001G027082F01LogY ^ 2) = N3.frac (2869228616741194982121) (4602990349613175112360681) := hBridge9.trans hBridge8
  have hInt11 : (448911010472438220074788750733839310755151257609965372331652645618666332168815604811734407229305121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2066333049039732116789374828517277745385130023779607988471198835244640993804561313101640341168490867165461183985221552347401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (67773609310396167635102605378349273021808274167616831781244057591910449709348345966881 : Int) * (2869228616741194982121 : Int) * (2066333049039732116789374828517277745385130023779607988471198835244640993804561313101640341168490867165461183985221552347401 : Int) = (194457979293226169616464168057442035442375200165192325684760325911939366265464717046996670402179285253134601 : Int) * 448911010472438220074788750733839310755151257609965372331652645618666332168815604811734407229305121 * 4602990349613175112360681 := rfl
  have hBridge15 : (q11EdgeS001G027082F01LogP4 * (q11EdgeS001G027082F01LogY ^ 2)) = N3.frac (194457979293226169616464168057442035442375200165192325684760325911939366265464717046996670402179285253134601) (2066333049039732116789374828517277745385130023779607988471198835244640993804561313101640341168490867165461183985221552347401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2066333049039732116789374828517277745385130023779607988471198835244640993804561313101640341168490867165461183985221552347401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2066333049039732116789374828517277745385130023779607988471198835244640993804561313101640341168490867165461183985221552347401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (194457979293226169616464168057442035442375200165192325684760325911939366265464717046996670402179285253134601 : Int) * 2066333049039732116789374828517277745385130023779607988471198835244640993804561313101640341168490867165461183985221552347401 = (194457979293226169616464168057442035442375200165192325684760325911939366265464717046996670402179285253134601 : Int) * 2066333049039732116789374828517277745385130023779607988471198835244640993804561313101640341168490867165461183985221552347401 := rfl
  have hBridge19 : (q11EdgeS001G027082F01LogP4 * (q11EdgeS001G027082F01LogY ^ 2)) = q11EdgeS001G027082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F01LogY ^ 2) 4 q11EdgeS001G027082F01LogP4 q11EdgeS001G027082F01LogP5 q11EdgeS001G027082F01LogP4_exact hBridge19
theorem q11EdgeS001G027082F01LogP6_exact : (q11EdgeS001G027082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G027082F01LogP6 := by
  have hBridge1 : q11EdgeS001G027082F01LogP6 = N3.frac (557944398941791259309157294734330292323122032083402882810519644290465064592246450289153055066058055046210406101575875547401468721) (9511311083816654650646359505031581052262003865553750913885109376844898391917347272256393294026019207007779154256239402563781635239354165806124940081) := rfl
  have hBridge2 : q11EdgeS001G027082F01LogP5 = N3.frac (194457979293226169616464168057442035442375200165192325684760325911939366265464717046996670402179285253134601) (2066333049039732116789374828517277745385130023779607988471198835244640993804561313101640341168490867165461183985221552347401) := rfl
  have hBridge3 : q11EdgeS001G027082F01LogY = N3.frac (-53565181011) (2145458074541) := rfl
  have hInt4 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53565181011 : Int) * (-53565181011 : Int) * (4602990349613175112360681 : Int) = (2869228616741194982121 : Int) * 2145458074541 * 2145458074541 := rfl
  have hBridge8 : (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) = N3.frac (2869228616741194982121) (4602990349613175112360681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F01LogY ^ 2) = (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) := pow_two q11EdgeS001G027082F01LogY
  have hBridge10 : (q11EdgeS001G027082F01LogY ^ 2) = N3.frac (2869228616741194982121) (4602990349613175112360681) := hBridge9.trans hBridge8
  have hInt11 : (2066333049039732116789374828517277745385130023779607988471198835244640993804561313101640341168490867165461183985221552347401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9511311083816654650646359505031581052262003865553750913885109376844898391917347272256393294026019207007779154256239402563781635239354165806124940081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (194457979293226169616464168057442035442375200165192325684760325911939366265464717046996670402179285253134601 : Int) * (2869228616741194982121 : Int) * (9511311083816654650646359505031581052262003865553750913885109376844898391917347272256393294026019207007779154256239402563781635239354165806124940081 : Int) = (557944398941791259309157294734330292323122032083402882810519644290465064592246450289153055066058055046210406101575875547401468721 : Int) * 2066333049039732116789374828517277745385130023779607988471198835244640993804561313101640341168490867165461183985221552347401 * 4602990349613175112360681 := rfl
  have hBridge15 : (q11EdgeS001G027082F01LogP5 * (q11EdgeS001G027082F01LogY ^ 2)) = N3.frac (557944398941791259309157294734330292323122032083402882810519644290465064592246450289153055066058055046210406101575875547401468721) (9511311083816654650646359505031581052262003865553750913885109376844898391917347272256393294026019207007779154256239402563781635239354165806124940081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9511311083816654650646359505031581052262003865553750913885109376844898391917347272256393294026019207007779154256239402563781635239354165806124940081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9511311083816654650646359505031581052262003865553750913885109376844898391917347272256393294026019207007779154256239402563781635239354165806124940081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (557944398941791259309157294734330292323122032083402882810519644290465064592246450289153055066058055046210406101575875547401468721 : Int) * 9511311083816654650646359505031581052262003865553750913885109376844898391917347272256393294026019207007779154256239402563781635239354165806124940081 = (557944398941791259309157294734330292323122032083402882810519644290465064592246450289153055066058055046210406101575875547401468721 : Int) * 9511311083816654650646359505031581052262003865553750913885109376844898391917347272256393294026019207007779154256239402563781635239354165806124940081 := rfl
  have hBridge19 : (q11EdgeS001G027082F01LogP5 * (q11EdgeS001G027082F01LogY ^ 2)) = q11EdgeS001G027082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F01LogY ^ 2) 5 q11EdgeS001G027082F01LogP5 q11EdgeS001G027082F01LogP6 q11EdgeS001G027082F01LogP5_exact hBridge19
def q11EdgeS001G027082F01LogPositive : QI := ⟨((2993579596091 : Rat) / 1099511627776), ((2993579596093 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G027082F01LogPositive_exact : logPos q11EdgeS001G027082F01LogArgument q11EdgeS001G027082F01LogK = q11EdgeS001G027082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G027082F01LogArgument q11EdgeS001G027082F01LogK q11EdgeS001G027082F01LogDown q11EdgeS001G027082F01LogUp q11EdgeS001G027082F01LogY q11EdgeS001G027082F01LogH0 q11EdgeS001G027082F01LogP6 q11EdgeS001G027082F01LogPositive
    q11EdgeS001G027082F01LogDown_exact q11EdgeS001G027082F01LogUp_exact q11EdgeS001G027082F01LogY_exact q11EdgeS001G027082F01LogH0_exact q11EdgeS001G027082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F01LogDown = N3.frac (1045946446765) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G027082F01LogUp = N3.frac (522973223383) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G027082F01LogY = N3.frac (-53565181011) (2145458074541) := rfl
  have hBridge7 : q11EdgeS001G027082F01LogH0 = N3.frac (795703582697003715892251300097604454755530400729469099904922837430120513968182366340717971664531763900703261557426896738731372) (795538223880296864963909308979151931973275059155149075561411551569186782614756105544131531349868983858702555834310297653749385) := rfl
  have hBridge8 : q11EdgeS001G027082F01LogP6 = N3.frac (557944398941791259309157294734330292323122032083402882810519644290465064592246450289153055066058055046210406101575875547401468721) (9511311083816654650646359505031581052262003865553750913885109376844898391917347272256393294026019207007779154256239402563781635239354165806124940081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1045946446765 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1045946446764 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G027082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2145458074541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2145458074540 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-53565181011 : Int) * 1 < (0 : Int) * 2145458074541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53565181010 rfl
  have hBridge16 : q11EdgeS001G027082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G027082F01LogY) = N3.frac (53565181011) (2145458074541) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-53565181011) (2145458074541))
  have hInt18 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (795538223880296864963909308979151931973275059155149075561411551569186782614756105544131531349868983858702555834310297653749385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1706793906029988697572947549498557146282482923084784009839802146029702801773841367575036210351935688722108193846714917028941745451462907285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-53565181011 : Int) * (795703582697003715892251300097604454755530400729469099904922837430120513968182366340717971664531763900703261557426896738731372 : Int) * (1706793906029988697572947549498557146282482923084784009839802146029702801773841367575036210351935688722108193846714917028941745451462907285 : Int) = (-42622006438266211609108058262028264586459945668387378778338434676932131394250042347698871851911412901900285635521649495210151515684377092 : Int) * 2145458074541 * 795538223880296864963909308979151931973275059155149075561411551569186782614756105544131531349868983858702555834310297653749385 := rfl
  have hBridge22 : (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogH0) = N3.frac (-42622006438266211609108058262028264586459945668387378778338434676932131394250042347698871851911412901900285635521649495210151515684377092) (1706793906029988697572947549498557146282482923084784009839802146029702801773841367575036210351935688722108193846714917028941745451462907285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1706793906029988697572947549498557146282482923084784009839802146029702801773841367575036210351935688722108193846714917028941745451462907285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1706793906029988697572947549498557146282482923084784009839802146029702801773841367575036210351935688722108193846714917028941745451462907285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-42622006438266211609108058262028264586459945668387378778338434676932131394250042347698871851911412901900285635521649495210151515684377092 : Int) * (1706793906029988697572947549498557146282482923084784009839802146029702801773841367575036210351935688722108193846714917028941745451462907285 : Int) = (-85244012876532423218216116524056529172919891336774757556676869353864262788500084695397743703822825803800571271043298990420303031368754184 : Int) * 1 * 1706793906029988697572947549498557146282482923084784009839802146029702801773841367575036210351935688722108193846714917028941745451462907285 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogH0)) = N3.frac (-85244012876532423218216116524056529172919891336774757556676869353864262788500084695397743703822825803800571271043298990420303031368754184) (1706793906029988697572947549498557146282482923084784009839802146029702801773841367575036210351935688722108193846714917028941745451462907285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9511311083816654650646359505031581052262003865553750913885109376844898391917347272256393294026019207007779154256239402563781635239354165806124940081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20406119164245751752243691484776329685783017506045249470444265865336840073521779075951640065078287645821993558299148813560027126084201182238776075050661256577821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53565181011 : Int) * (557944398941791259309157294734330292323122032083402882810519644290465064592246450289153055066058055046210406101575875547401468721 : Int) * (20406119164245751752243691484776329685783017506045249470444265865336840073521779075951640065078287645821993558299148813560027126084201182238776075050661256577821 : Int) = (29886392723390645657472649302315479264148575349189624866584705161390093846255488016860696684497050280784862372422730626047368382727619656931 : Int) * 2145458074541 * 9511311083816654650646359505031581052262003865553750913885109376844898391917347272256393294026019207007779154256239402563781635239354165806124940081 := rfl
  have hBridge32 : ((-q11EdgeS001G027082F01LogY) * q11EdgeS001G027082F01LogP6) = N3.frac (29886392723390645657472649302315479264148575349189624866584705161390093846255488016860696684497050280784862372422730626047368382727619656931) (20406119164245751752243691484776329685783017506045249470444265865336840073521779075951640065078287645821993558299148813560027126084201182238776075050661256577821) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2145458074541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-53565181011 : Int) * (-53565181011 : Int) * (4602990349613175112360681 : Int) = (2869228616741194982121 : Int) * 2145458074541 * 2145458074541 := rfl
  have hBridge37 : (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) = N3.frac (2869228616741194982121) (4602990349613175112360681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G027082F01LogY ^ 2) = (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogY) := pow_two q11EdgeS001G027082F01LogY
  have hBridge39 : (q11EdgeS001G027082F01LogY ^ 2) = N3.frac (2869228616741194982121) (4602990349613175112360681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4602990349613175112360681 - (2869228616741194982121 : Int) * 1) * (4602990349613175112360681 : Int) = (4600121120996433917378560 : Int) * 1 * 4602990349613175112360681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G027082F01LogY ^ 2)) = N3.frac (4600121120996433917378560) (4602990349613175112360681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20406119164245751752243691484776329685783017506045249470444265865336840073521779075951640065078287645821993558299148813560027126084201182238776075050661256577821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4602990349613175112360681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20393399211211827789636166809235353712926215293450443415932570020673185546497037402675311300451006506959315969027582074958444921353322803828116011543652424744960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4600121120996433917378560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (29886392723390645657472649302315479264148575349189624866584705161390093846255488016860696684497050280784862372422730626047368382727619656931 : Int) * 4602990349613175112360681 * (20393399211211827789636166809235353712926215293450443415932570020673185546497037402675311300451006506959315969027582074958444921353322803828116011543652424744960 : Int) = (29886392723390645657472649302315479264148575349189624866584705161390093846255488016860696684497050280784862372422730626047368382727619656931 : Int) * 20406119164245751752243691484776329685783017506045249470444265865336840073521779075951640065078287645821993558299148813560027126084201182238776075050661256577821 * (4600121120996433917378560 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G027082F01LogY) * q11EdgeS001G027082F01LogP6) / ((1 : Rat) - (q11EdgeS001G027082F01LogY ^ 2))) = N3.frac (29886392723390645657472649302315479264148575349189624866584705161390093846255488016860696684497050280784862372422730626047368382727619656931) (20393399211211827789636166809235353712926215293450443415932570020673185546497037402675311300451006506959315969027582074958444921353322803828116011543652424744960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20393399211211827789636166809235353712926215293450443415932570020673185546497037402675311300451006506959315969027582074958444921353322803828116011543652424744960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10196699605605913894818083404617676856463107646725221707966285010336592773248518701337655650225503253479657984513791037479222460676661401914058005771826212372480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (29886392723390645657472649302315479264148575349189624866584705161390093846255488016860696684497050280784862372422730626047368382727619656931 : Int) * (10196699605605913894818083404617676856463107646725221707966285010336592773248518701337655650225503253479657984513791037479222460676661401914058005771826212372480 : Int) = (29886392723390645657472649302315479264148575349189624866584705161390093846255488016860696684497050280784862372422730626047368382727619656931 : Int) * 1 * 20393399211211827789636166809235353712926215293450443415932570020673185546497037402675311300451006506959315969027582074958444921353322803828116011543652424744960 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G027082F01LogY) * q11EdgeS001G027082F01LogP6) / ((1 : Rat) - (q11EdgeS001G027082F01LogY ^ 2)))) = N3.frac (29886392723390645657472649302315479264148575349189624866584705161390093846255488016860696684497050280784862372422730626047368382727619656931) (10196699605605913894818083404617676856463107646725221707966285010336592773248518701337655650225503253479657984513791037479222460676661401914058005771826212372480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G027082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G027082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G027082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G027082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((522973223383 : Int) * 1099511627776 - (1045946446765 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G027082F01LogUp - q11EdgeS001G027082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1045946446765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1045946446765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1045946446765 : Int) = (1 : Int) * 1099511627776 * (1045946446765 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G027082F01LogUp - q11EdgeS001G027082F01LogDown) / q11EdgeS001G027082F01LogDown) = N3.frac (1) (1045946446765) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1706793906029988697572947549498557146282482923084784009839802146029702801773841367575036210351935688722108193846714917028941745451462907285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10196699605605913894818083404617676856463107646725221707966285010336592773248518701337655650225503253479657984513791037479222460676661401914058005771826212372480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (71376897239241397263726583832323737995241753527076551955763995072356149412739630909363589551578522774357605891596537262354557224736629813398406040402783486607360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-85244012876532423218216116524056529172919891336774757556676869353864262788500084695397743703822825803800571271043298990420303031368754184 : Int) * 10196699605605913894818083404617676856463107646725221707966285010336592773248518701337655650225503253479657984513791037479222460676661401914058005771826212372480 - (29886392723390645657472649302315479264148575349189624866584705161390093846255488016860696684497050280784862372422730626047368382727619656931 : Int) * 1706793906029988697572947549498557146282482923084784009839802146029702801773841367575036210351935688722108193846714917028941745451462907285) * (71376897239241397263726583832323737995241753527076551955763995072356149412739630909363589551578522774357605891596537262354557224736629813398406040402783486607360 : Int) = (-3564843491562079801068531473664301545023462084852088102621460533022200860619121616569269428572733174410715969684209986284014045710524822760459011392986194979381 : Int) * 1706793906029988697572947549498557146282482923084784009839802146029702801773841367575036210351935688722108193846714917028941745451462907285 * 10196699605605913894818083404617676856463107646725221707966285010336592773248518701337655650225503253479657984513791037479222460676661401914058005771826212372480 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082F01LogY) * q11EdgeS001G027082F01LogP6) / ((1 : Rat) - (q11EdgeS001G027082F01LogY ^ 2))))) = N3.frac (-3564843491562079801068531473664301545023462084852088102621460533022200860619121616569269428572733174410715969684209986284014045710524822760459011392986194979381) (71376897239241397263726583832323737995241753527076551955763995072356149412739630909363589551578522774357605891596537262354557224736629813398406040402783486607360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G027082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (71376897239241397263726583832323737995241753527076551955763995072356149412739630909363589551578522774357605891596537262354557224736629813398406040402783486607360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6807031368183269239781053908569692420505690911014228053642653949008574429773295489250525431783535268245468701514867521510558817361510258998718837776449536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3564843491562079801068531473664301545023462084852088102621460533022200860619121616569269428572733174410715969684209986284014045710524822760459011392986194979381 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 71376897239241397263726583832323737995241753527076551955763995072356149412739630909363589551578522774357605891596537262354557224736629813398406040402783486607360) * (6807031368183269239781053908569692420505690911014228053642653949008574429773295489250525431783535268245468701514867521510558817361510258998718837776449536000000000000000000000 : Int) = (18533128435366286740187493236993986353562818325879984496705041415785887688965941704201914141240275020607565329952210963810860903374512727102699889278055699056836129745947368923 : Int) * 71376897239241397263726583832323737995241753527076551955763995072356149412739630909363589551578522774357605891596537262354557224736629813398406040402783486607360 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082F01LogY) * q11EdgeS001G027082F01LogP6) / ((1 : Rat) - (q11EdgeS001G027082F01LogY ^ 2))))) + ((q11EdgeS001G027082F01LogK : Rat) * L2.lo)) = N3.frac (18533128435366286740187493236993986353562818325879984496705041415785887688965941704201914141240275020607565329952210963810860903374512727102699889278055699056836129745947368923) (6807031368183269239781053908569692420505690911014228053642653949008574429773295489250525431783535268245468701514867521510558817361510258998718837776449536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1706793906029988697572947549498557146282482923084784009839802146029702801773841367575036210351935688722108193846714917028941745451462907285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10196699605605913894818083404617676856463107646725221707966285010336592773248518701337655650225503253479657984513791037479222460676661401914058005771826212372480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (71376897239241397263726583832323737995241753527076551955763995072356149412739630909363589551578522774357605891596537262354557224736629813398406040402783486607360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-85244012876532423218216116524056529172919891336774757556676869353864262788500084695397743703822825803800571271043298990420303031368754184 : Int) * 10196699605605913894818083404617676856463107646725221707966285010336592773248518701337655650225503253479657984513791037479222460676661401914058005771826212372480 + (29886392723390645657472649302315479264148575349189624866584705161390093846255488016860696684497050280784862372422730626047368382727619656931 : Int) * 1706793906029988697572947549498557146282482923084784009839802146029702801773841367575036210351935688722108193846714917028941745451462907285) * (71376897239241397263726583832323737995241753527076551955763995072356149412739630909363589551578522774357605891596537262354557224736629813398406040402783486607360 : Int) = (-3564843491562079800650121975536832505818844994619671392923380478133546112486935744309808114725156342174666216101251282353025972496606593995795854034799519782347 : Int) * 1706793906029988697572947549498557146282482923084784009839802146029702801773841367575036210351935688722108193846714917028941745451462907285 * 10196699605605913894818083404617676856463107646725221707966285010336592773248518701337655650225503253479657984513791037479222460676661401914058005771826212372480 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082F01LogY) * q11EdgeS001G027082F01LogP6) / ((1 : Rat) - (q11EdgeS001G027082F01LogY ^ 2))))) = N3.frac (-3564843491562079800650121975536832505818844994619671392923380478133546112486935744309808114725156342174666216101251282353025972496606593995795854034799519782347) (71376897239241397263726583832323737995241753527076551955763995072356149412739630909363589551578522774357605891596537262354557224736629813398406040402783486607360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (71376897239241397263726583832323737995241753527076551955763995072356149412739630909363589551578522774357605891596537262354557224736629813398406040402783486607360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1045946446765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (71376897239241397263726583832323737995241753527076551955763995072356149412739630909363589551578522774357605891596537262354557224736629813398406040402783486607360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3564843491562079800650121975536832505818844994619671392923380478133546112486935744309808114725156342174666216101251282353025972496606593995795854034799519782347 : Int) * 1045946446765 + (1 : Int) * 71376897239241397263726583832323737995241753527076551955763995072356149412739630909363589551578522774357605891596537262354557224736629813398406040402783486607360) * (71376897239241397263726583832323737995241753527076551955763995072356149412739630909363589551578522774357605891596537262354557224736629813398406040402783486607360 : Int) = (-3564843491493838355344769609909948369795156670966129205800621442718406575811484959465303962642289650921349883339821725060851831934689775077831613118820766373323 : Int) * 71376897239241397263726583832323737995241753527076551955763995072356149412739630909363589551578522774357605891596537262354557224736629813398406040402783486607360 * 1045946446765 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082F01LogY) * q11EdgeS001G027082F01LogP6) / ((1 : Rat) - (q11EdgeS001G027082F01LogY ^ 2))))) + ((q11EdgeS001G027082F01LogUp - q11EdgeS001G027082F01LogDown) / q11EdgeS001G027082F01LogDown)) = N3.frac (-3564843491493838355344769609909948369795156670966129205800621442718406575811484959465303962642289650921349883339821725060851831934689775077831613118820766373323) (71376897239241397263726583832323737995241753527076551955763995072356149412739630909363589551578522774357605891596537262354557224736629813398406040402783486607360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G027082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (71376897239241397263726583832323737995241753527076551955763995072356149412739630909363589551578522774357605891596537262354557224736629813398406040402783486607360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6807031368183269239781053908569692420505690911014228053642653949008574429773295489250525431783535268245468701514867521510558817361510258998718837776449536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3564843491493838355344769609909948369795156670966129205800621442718406575811484959465303962642289650921349883339821725060851831934689775077831613118820766373323 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 71376897239241397263726583832323737995241753527076551955763995072356149412739630909363589551578522774357605891596537262354557224736629813398406040402783486607360) * (6807031368183269239781053908569692420505690911014228053642653949008574429773295489250525431783535268245468701514867521510558817361510258998718837776449536000000000000000000000 : Int) = (18533128435372794751624839643235529051877791370200592049119154089012444513900967170872273758815100502702026813387908743687626406050734688766141130272805907707391895294807073317 : Int) * 71376897239241397263726583832323737995241753527076551955763995072356149412739630909363589551578522774357605891596537262354557224736629813398406040402783486607360 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082F01LogY) * q11EdgeS001G027082F01LogP6) / ((1 : Rat) - (q11EdgeS001G027082F01LogY ^ 2))))) + ((q11EdgeS001G027082F01LogUp - q11EdgeS001G027082F01LogDown) / q11EdgeS001G027082F01LogDown)) + ((q11EdgeS001G027082F01LogK : Rat) * L2.hi)) = N3.frac (18533128435372794751624839643235529051877791370200592049119154089012444513900967170872273758815100502702026813387908743687626406050734688766141130272805907707391895294807073317) (6807031368183269239781053908569692420505690911014228053642653949008574429773295489250525431783535268245468701514867521510558817361510258998718837776449536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6807031368183269239781053908569692420505690911014228053642653949008574429773295489250525431783535268245468701514867521510558817361510258998718837776449536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2993579596091 : Int) * 6807031368183269239781053908569692420505690911014228053642653949008574429773295489250525431783535268245468701514867521510558817361510258998718837776449536000000000000000000000 ≤ (18533128435366286740187493236993986353562818325879984496705041415785887688965941704201914141240275020607565329952210963810860903374512727102699889278055699056836129745947368923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6419701208643495553892597027454711197602341612067105693862643807608802003189962022009077379812566714158650234880581388459820464380891107233236615451117181454524943752126005248 rfl
  have hInt115 : (18533128435366286740187493236993986353562818325879984496705041415785887688965941704201914141240275020607565329952210963810860903374512727102699889278055699056836129745947368923 : Int) * 1099511627776 < ((2993579596091 : Int)+1) * 6807031368183269239781053908569692420505690911014228053642653949008574429773295489250525431783535268245468701514867521510558817361510258998718837776449536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 387330159539773685888456881114981222903349298947122359780010141399772426583333467241448051970968554086818466634286133050738352980619151765482222325332354545475056247873994751 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082F01LogY) * q11EdgeS001G027082F01LogP6) / ((1 : Rat) - (q11EdgeS001G027082F01LogY ^ 2))))) + ((q11EdgeS001G027082F01LogK : Rat) * L2.lo))) = N3.frac (2993579596091) 1099511627776 := root129_rdn_cert (2993579596091 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6807031368183269239781053908569692420505690911014228053642653949008574429773295489250525431783535268245468701514867521510558817361510258998718837776449536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2993579596093 : Int)-1) * 6807031368183269239781053908569692420505690911014228053642653949008574429773295489250525431783535268245468701514867521510558817361510258998718837776449536000000000000000000000 < (18533128435372794751624839643235529051877791370200592049119154089012444513900967170872273758815100502702026813387908743687626406050734688766141130272805907707391895294807073317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6768304089521798878733921576588323091610052677173141414222258474672343868157804463751775244834318892432908512057488396324955005469528404101821161562873791143080582653245652991 rfl
  have hInt119 : (18533128435372794751624839643235529051877791370200592049119154089012444513900967170872273758815100502702026813387908743687626406050734688766141130272805907707391895294807073317 : Int) * 1099511627776 ≤ (2993579596093 : Int) * 6807031368183269239781053908569692420505690911014228053642653949008574429773295489250525431783535268245468701514867521510558817361510258998718837776449536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38727278661470361047132331981369328895638233841086639420395474336230561615491025498750186949216375812560189457379125185603811891981854896897676213575744856919417346754347008 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082F01LogY) * q11EdgeS001G027082F01LogP6) / ((1 : Rat) - (q11EdgeS001G027082F01LogY ^ 2))))) + ((q11EdgeS001G027082F01LogUp - q11EdgeS001G027082F01LogDown) / q11EdgeS001G027082F01LogDown)) + ((q11EdgeS001G027082F01LogK : Rat) * L2.hi))) = N3.frac (2993579596093) 1099511627776 := root129_rup_cert (2993579596093 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G027082F01LogPositive.lo = N3.frac (2993579596091) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G027082F01LogPositive.hi = N3.frac (2993579596093) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2993579596091 : Int) * 1099511627776 = (2993579596091 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082F01LogY) * q11EdgeS001G027082F01LogP6) / ((1 : Rat) - (q11EdgeS001G027082F01LogY ^ 2))))) + ((q11EdgeS001G027082F01LogK : Rat) * L2.lo))) = q11EdgeS001G027082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2993579596093 : Int) * 1099511627776 = (2993579596093 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G027082F01LogY * q11EdgeS001G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082F01LogY) * q11EdgeS001G027082F01LogP6) / ((1 : Rat) - (q11EdgeS001G027082F01LogY ^ 2))))) + ((q11EdgeS001G027082F01LogUp - q11EdgeS001G027082F01LogDown) / q11EdgeS001G027082F01LogDown)) + ((q11EdgeS001G027082F01LogK : Rat) * L2.hi))) = q11EdgeS001G027082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G027082F01LogValue : QI := ⟨((2993579596091 : Rat) / 1099511627776), ((2993579596093 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G027082F01LogValue_exact : logI q11EdgeS001G027082F01LogArgument = q11EdgeS001G027082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G027082F01LogArgument q11EdgeS001G027082F01LogK q11EdgeS001G027082F01LogPositive q11EdgeS001G027082F01LogValue q11EdgeS001G027082F01LogK_exact q11EdgeS001G027082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F01LogArgument = N3.frac (1494372233505814706875369984926101477864441) (98181391841682553141533422393886025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98181391841682553141533422393886025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98181391841682553141533422393886024999999 rfl
  have hInt7 : (0 : Int) * 98181391841682553141533422393886025000000 < (1494372233505814706875369984926101477864441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1494372233505814706875369984926101477864440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G027082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082F01LogPositive.lo = N3.frac (2993579596091) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G027082F01LogPositive.hi = N3.frac (2993579596093) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G027082F01LogValue.lo = N3.frac (2993579596091) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G027082F01LogValue.hi = N3.frac (2993579596093) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2993579596091 : Int) * 1099511627776 = (2993579596091 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G027082F01LogPositive.lo = q11EdgeS001G027082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2993579596093 : Int) * 1099511627776 = (2993579596093 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G027082F01LogPositive.hi = q11EdgeS001G027082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G027082F01AtanMagnitude : Rat := ((1221882617724661314229 : Rat) / 37082367887500000000)
def q11EdgeS001G027082F01AtanReduced : Rat := ((37082367887500000000 : Rat) / 1221882617724661314229)
def q11EdgeS001G027082F01AtanRatio : Rat := ((37082367887500000000 : Rat) / 1221882617724661314229)
def q11EdgeS001G027082F01AtanDown : Rat := ((33368585563 : Rat) / 1099511627776)
def q11EdgeS001G027082F01AtanUp : Rat := ((8342146391 : Rat) / 274877906944)
def q11EdgeS001G027082F01AtanIndex : Nat := 0
theorem q11EdgeS001G027082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G027082F01AtanArgument = q11EdgeS001G027082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G027082F01AtanArgument = N3.frac (1221882617724661314229) (37082367887500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt5 : (0 : Int) * 37082367887500000000 ≤ (1221882617724661314229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1221882617724661314229 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G027082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G027082F01AtanMagnitude = N3.frac (1221882617724661314229) (37082367887500000000) := rfl
  have hInt8 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1221882617724661314229 : Int) * 37082367887500000000 = (1221882617724661314229 : Int) * 37082367887500000000 := rfl
  have hBridge11 : q11EdgeS001G027082F01AtanArgument = q11EdgeS001G027082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G027082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G027082F01AtanMagnitude = q11EdgeS001G027082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G027082F01AtanMagnitude = N3.frac (1221882617724661314229) (37082367887500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt5 : (1 : Int) * 37082367887500000000 < (1221882617724661314229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1184800249837161314228 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G027082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1221882617724661314229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1221882617724661314229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 37082367887500000000 * (1221882617724661314229 : Int) = (37082367887500000000 : Int) * 1 * (1221882617724661314229 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G027082F01AtanMagnitude) = N3.frac (37082367887500000000) (1221882617724661314229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G027082F01AtanReduced = N3.frac (37082367887500000000) (1221882617724661314229) := rfl
  have hInt14 : (1221882617724661314229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1221882617724661314229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (37082367887500000000 : Int) * 1221882617724661314229 = (37082367887500000000 : Int) * 1221882617724661314229 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G027082F01AtanMagnitude) = q11EdgeS001G027082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G027082F01AtanIndex_exact : atIdx q11EdgeS001G027082F01AtanReduced = q11EdgeS001G027082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G027082F01AtanReduced = N3.frac (37082367887500000000) (1221882617724661314229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1221882617724661314229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1221882617724661314228 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (37082367887500000000 : Int) * 8 < (1 : Int) * 1221882617724661314229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 925223674624661314228 rfl
  have hBridge13 : q11EdgeS001G027082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G027082F01AtanIndex]
theorem q11EdgeS001G027082F01AtanRatio_exact : (q11EdgeS001G027082F01AtanReduced - (q11EdgeS001G027082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G027082F01AtanReduced * ((q11EdgeS001G027082F01AtanIndex : Rat) / 4)) = q11EdgeS001G027082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G027082F01AtanReduced = N3.frac (37082367887500000000) (1221882617724661314229) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G027082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G027082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G027082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G027082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1221882617724661314229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1221882617724661314229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((37082367887500000000 : Int) * 1 - (0 : Int) * 1221882617724661314229) * (1221882617724661314229 : Int) = (37082367887500000000 : Int) * 1221882617724661314229 * 1 := rfl
  have hBridge16 : (q11EdgeS001G027082F01AtanReduced - ((q11EdgeS001G027082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (37082367887500000000) (1221882617724661314229) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1221882617724661314229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37082367887500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1221882617724661314229 * 1 := rfl
  have hBridge22 : (q11EdgeS001G027082F01AtanReduced * ((q11EdgeS001G027082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G027082F01AtanReduced * ((q11EdgeS001G027082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1221882617724661314229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1221882617724661314229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (37082367887500000000 : Int) * 1 * (1221882617724661314229 : Int) = (37082367887500000000 : Int) * 1221882617724661314229 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082F01AtanReduced - ((q11EdgeS001G027082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082F01AtanReduced * ((q11EdgeS001G027082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (37082367887500000000) (1221882617724661314229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G027082F01AtanRatio = N3.frac (37082367887500000000) (1221882617724661314229) := rfl
  have hInt35 : (1221882617724661314229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1221882617724661314229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (37082367887500000000 : Int) * 1221882617724661314229 = (37082367887500000000 : Int) * 1221882617724661314229 := rfl
  have hBridge38 : ((q11EdgeS001G027082F01AtanReduced - ((q11EdgeS001G027082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082F01AtanReduced * ((q11EdgeS001G027082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G027082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G027082F01AtanDown_exact : rdn q11EdgeS001G027082F01AtanRatio = q11EdgeS001G027082F01AtanDown := by
  have hBridge1 : q11EdgeS001G027082F01AtanRatio = N3.frac (37082367887500000000) (1221882617724661314229) := rfl
  have hInt2 : 0 < (1221882617724661314229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (33368585563 : Int) * 1221882617724661314229 ≤ (37082367887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 285814004153584124073 rfl
  have hInt4 : (37082367887500000000 : Int) * 1099511627776 < ((33368585563 : Int)+1) * 1221882617724661314229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 936068613571077190155 rfl
  have hBridge5 : (rdn q11EdgeS001G027082F01AtanRatio) = N3.frac (33368585563) 1099511627776 := root129_rdn_cert (33368585563 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082F01AtanDown = N3.frac (33368585563) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33368585563 : Int) * 1099511627776 = (33368585563 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G027082F01AtanRatio) = q11EdgeS001G027082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G027082F01AtanUp_exact : rup q11EdgeS001G027082F01AtanRatio = q11EdgeS001G027082F01AtanUp := by
  have hBridge1 : q11EdgeS001G027082F01AtanRatio = N3.frac (37082367887500000000) (1221882617724661314229) := rfl
  have hInt2 : 0 < (1221882617724661314229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((33368585564 : Int)-1) * 1221882617724661314229 < (37082367887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285814004153584124072 rfl
  have hInt4 : (37082367887500000000 : Int) * 1099511627776 ≤ (33368585564 : Int) * 1221882617724661314229 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 936068613571077190156 rfl
  have hBridge5 : (rup q11EdgeS001G027082F01AtanRatio) = N3.frac (33368585564) 1099511627776 := root129_rup_cert (33368585564 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082F01AtanUp = N3.frac (8342146391) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33368585564 : Int) * 274877906944 = (8342146391 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G027082F01AtanRatio) = q11EdgeS001G027082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G027082F01AtanH0 : Rat := ((8944750360215595894296768866013503182954529194769644118332744362256721774980783370243490370547792736626509171455655527810013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G027082F01AtanH1 : Rat := ((2465702571428434790718283063403116079585357894379828486701017664922683496387549264686195773361022683 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G027082F01AtanH2 : Rat := ((1223620065505202375998576049495679054116284017824627169451045172001641988013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G027082F01AtanH3 : Rat := ((144585090998312328405091143338775776412739611091279 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G027082F01AtanH4 : Rat := ((13288162853238643653525215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G027082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082F01AtanP1 : Rat := ((1113462502475252026969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G027082F01AtanP2 : Rat := ((1239798744418450626284812922014143103326961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G027082F01AtanP3 : Rat := ((1380469412525843435625044596012103510304667751058192222796811209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G027082F01AtanP4 : Rat := ((1537100926661566657962949820614361306582590063701701387424771394951801095306869495521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G027082F01AtanP5 : Rat := ((1711504244357616849267042099027716944308849953794334978679089709948644789439020490872194534358309716705849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G027082F01AtanP6 : Rat := ((1905695798919447301039241650651162575687905632189592448092175574688487101586918653271296581166264316829275632167340898788041681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G027082F01AtanH6_exact : hsum (-q11EdgeS001G027082F01AtanDown ^ 2) 6 0 = q11EdgeS001G027082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G027082F01AtanDown = N3.frac (33368585563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33368585563 : Int) * (33368585563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1113462502475252026969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanDown) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F01AtanDown ^ 2) = (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanDown) := pow_two q11EdgeS001G027082F01AtanDown
  have hBridge8 : (q11EdgeS001G027082F01AtanDown ^ 2) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F01AtanDown ^ 2)) = N3.frac (-1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G027082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G027082F01AtanH5_exact : hsum (-q11EdgeS001G027082F01AtanDown ^ 2) 5 1 = q11EdgeS001G027082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G027082F01AtanDown = N3.frac (33368585563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33368585563 : Int) * (33368585563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1113462502475252026969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanDown) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F01AtanDown ^ 2) = (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanDown) := pow_two q11EdgeS001G027082F01AtanDown
  have hBridge8 : (q11EdgeS001G027082F01AtanDown ^ 2) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F01AtanDown ^ 2)) = N3.frac (-1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1113462502475252026969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F01AtanDown ^ 2)) * q11EdgeS001G027082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082F01AtanDown ^ 2)) * q11EdgeS001G027082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082F01AtanDown ^ 2)) * q11EdgeS001G027082F01AtanH6)) = q11EdgeS001G027082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F01AtanDown ^ 2) 5 0 q11EdgeS001G027082F01AtanH6 q11EdgeS001G027082F01AtanH5 q11EdgeS001G027082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_310f64a615dd2b84 : q11EdgeS001G027082F01AtanH4 = N3.frac (13288162853238643653525215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G027082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F01AtanH4_exact : hsum (-q11EdgeS001G027082F01AtanDown ^ 2) 4 2 = q11EdgeS001G027082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G027082F01AtanDown = N3.frac (33368585563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33368585563 : Int) * (33368585563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1113462502475252026969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanDown) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F01AtanDown ^ 2) = (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanDown) := pow_two q11EdgeS001G027082F01AtanDown
  have hBridge8 : (q11EdgeS001G027082F01AtanDown ^ 2) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F01AtanDown ^ 2)) = N3.frac (-1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F01AtanH4 = N3.frac (13288162853238643653525215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_310f64a615dd2b84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1113462502475252026969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1113462502475252026969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F01AtanDown ^ 2)) * q11EdgeS001G027082F01AtanH5) = N3.frac (-1113462502475252026969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1113462502475252026969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13288162853238643653525215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082F01AtanDown ^ 2)) * q11EdgeS001G027082F01AtanH5)) = N3.frac (13288162853238643653525215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13288162853238643653525215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13288162853238643653525215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082F01AtanDown ^ 2)) * q11EdgeS001G027082F01AtanH5)) = q11EdgeS001G027082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F01AtanDown ^ 2) 4 1 q11EdgeS001G027082F01AtanH5 q11EdgeS001G027082F01AtanH4 q11EdgeS001G027082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_abad88295d3af216 : q11EdgeS001G027082F01AtanH3 = N3.frac (144585090998312328405091143338775776412739611091279) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G027082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F01AtanH3_exact : hsum (-q11EdgeS001G027082F01AtanDown ^ 2) 3 3 = q11EdgeS001G027082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G027082F01AtanDown = N3.frac (33368585563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33368585563 : Int) * (33368585563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1113462502475252026969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanDown) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F01AtanDown ^ 2) = (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanDown) := pow_two q11EdgeS001G027082F01AtanDown
  have hBridge8 : (q11EdgeS001G027082F01AtanDown ^ 2) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F01AtanDown ^ 2)) = N3.frac (-1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F01AtanH3 = N3.frac (144585090998312328405091143338775776412739611091279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_abad88295d3af216
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F01AtanH4 = N3.frac (13288162853238643653525215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_310f64a615dd2b84
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1113462502475252026969 : Int) * (13288162853238643653525215 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-14795871063865785296236442876606076171101523335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F01AtanDown ^ 2)) * q11EdgeS001G027082F01AtanH4) = N3.frac (-14795871063865785296236442876606076171101523335) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-14795871063865785296236442876606076171101523335 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144585090998312328405091143338775776412739611091279 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082F01AtanDown ^ 2)) * q11EdgeS001G027082F01AtanH4)) = N3.frac (144585090998312328405091143338775776412739611091279) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144585090998312328405091143338775776412739611091279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144585090998312328405091143338775776412739611091279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082F01AtanDown ^ 2)) * q11EdgeS001G027082F01AtanH4)) = q11EdgeS001G027082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F01AtanDown ^ 2) 3 2 q11EdgeS001G027082F01AtanH4 q11EdgeS001G027082F01AtanH3 q11EdgeS001G027082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7a548289ceec8898 : q11EdgeS001G027082F01AtanH2 = N3.frac (1223620065505202375998576049495679054116284017824627169451045172001641988013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G027082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F01AtanH2_exact : hsum (-q11EdgeS001G027082F01AtanDown ^ 2) 2 4 = q11EdgeS001G027082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G027082F01AtanDown = N3.frac (33368585563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33368585563 : Int) * (33368585563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1113462502475252026969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanDown) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F01AtanDown ^ 2) = (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanDown) := pow_two q11EdgeS001G027082F01AtanDown
  have hBridge8 : (q11EdgeS001G027082F01AtanDown ^ 2) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F01AtanDown ^ 2)) = N3.frac (-1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F01AtanH2 = N3.frac (1223620065505202375998576049495679054116284017824627169451045172001641988013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7a548289ceec8898
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F01AtanH3 = N3.frac (144585090998312328405091143338775776412739611091279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_abad88295d3af216
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1113462502475252026969 : Int) * (144585090998312328405091143338775776412739611091279 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-160990077243592880529823703832695470432464542035353705445585098828703351 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F01AtanDown ^ 2)) * q11EdgeS001G027082F01AtanH3) = N3.frac (-160990077243592880529823703832695470432464542035353705445585098828703351) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-160990077243592880529823703832695470432464542035353705445585098828703351 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223620065505202375998576049495679054116284017824627169451045172001641988013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082F01AtanDown ^ 2)) * q11EdgeS001G027082F01AtanH3)) = N3.frac (1223620065505202375998576049495679054116284017824627169451045172001641988013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223620065505202375998576049495679054116284017824627169451045172001641988013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223620065505202375998576049495679054116284017824627169451045172001641988013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082F01AtanDown ^ 2)) * q11EdgeS001G027082F01AtanH3)) = q11EdgeS001G027082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F01AtanDown ^ 2) 2 3 q11EdgeS001G027082F01AtanH3 q11EdgeS001G027082F01AtanH2 q11EdgeS001G027082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c6506db9a992970e : q11EdgeS001G027082F01AtanH1 = N3.frac (2465702571428434790718283063403116079585357894379828486701017664922683496387549264686195773361022683) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G027082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F01AtanH1_exact : hsum (-q11EdgeS001G027082F01AtanDown ^ 2) 1 5 = q11EdgeS001G027082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G027082F01AtanDown = N3.frac (33368585563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33368585563 : Int) * (33368585563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1113462502475252026969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanDown) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F01AtanDown ^ 2) = (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanDown) := pow_two q11EdgeS001G027082F01AtanDown
  have hBridge8 : (q11EdgeS001G027082F01AtanDown ^ 2) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F01AtanDown ^ 2)) = N3.frac (-1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F01AtanH1 = N3.frac (2465702571428434790718283063403116079585357894379828486701017664922683496387549264686195773361022683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c6506db9a992970e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F01AtanH2 = N3.frac (1223620065505202375998576049495679054116284017824627169451045172001641988013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7a548289ceec8898
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1113462502475252026969 : Int) * (1223620065505202375998576049495679054116284017824627169451045172001641988013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1362455060216354447967007222716612780765828942105462587815392111980286889090570590325437050722597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F01AtanDown ^ 2)) * q11EdgeS001G027082F01AtanH2) = N3.frac (-1362455060216354447967007222716612780765828942105462587815392111980286889090570590325437050722597) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1362455060216354447967007222716612780765828942105462587815392111980286889090570590325437050722597 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465702571428434790718283063403116079585357894379828486701017664922683496387549264686195773361022683 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082F01AtanDown ^ 2)) * q11EdgeS001G027082F01AtanH2)) = N3.frac (2465702571428434790718283063403116079585357894379828486701017664922683496387549264686195773361022683) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465702571428434790718283063403116079585357894379828486701017664922683496387549264686195773361022683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465702571428434790718283063403116079585357894379828486701017664922683496387549264686195773361022683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082F01AtanDown ^ 2)) * q11EdgeS001G027082F01AtanH2)) = q11EdgeS001G027082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F01AtanDown ^ 2) 1 4 q11EdgeS001G027082F01AtanH2 q11EdgeS001G027082F01AtanH1 q11EdgeS001G027082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6f0ce28523ab6fb6 : q11EdgeS001G027082F01AtanH0 = N3.frac (8944750360215595894296768866013503182954529194769644118332744362256721774980783370243490370547792736626509171455655527810013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G027082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F01AtanH0_exact : hsum (-q11EdgeS001G027082F01AtanDown ^ 2) 0 6 = q11EdgeS001G027082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G027082F01AtanDown = N3.frac (33368585563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33368585563 : Int) * (33368585563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1113462502475252026969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanDown) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F01AtanDown ^ 2) = (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanDown) := pow_two q11EdgeS001G027082F01AtanDown
  have hBridge8 : (q11EdgeS001G027082F01AtanDown ^ 2) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F01AtanDown ^ 2)) = N3.frac (-1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F01AtanH0 = N3.frac (8944750360215595894296768866013503182954529194769644118332744362256721774980783370243490370547792736626509171455655527810013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6f0ce28523ab6fb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F01AtanH1 = N3.frac (2465702571428434790718283063403116079585357894379828486701017664922683496387549264686195773361022683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c6506db9a992970e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1113462502475252026969 : Int) * (2465702571428434790718283063403116079585357894379828486701017664922683496387549264686195773361022683 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2745467355542368860991064976932961597901377383615353625490308156622235307571369148230778567884849298895319429914536737827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F01AtanDown ^ 2)) * q11EdgeS001G027082F01AtanH1) = N3.frac (-2745467355542368860991064976932961597901377383615353625490308156622235307571369148230778567884849298895319429914536737827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2745467355542368860991064976932961597901377383615353625490308156622235307571369148230778567884849298895319429914536737827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944750360215595894296768866013503182954529194769644118332744362256721774980783370243490370547792736626509171455655527810013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082F01AtanDown ^ 2)) * q11EdgeS001G027082F01AtanH1)) = N3.frac (8944750360215595894296768866013503182954529194769644118332744362256721774980783370243490370547792736626509171455655527810013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944750360215595894296768866013503182954529194769644118332744362256721774980783370243490370547792736626509171455655527810013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944750360215595894296768866013503182954529194769644118332744362256721774980783370243490370547792736626509171455655527810013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082F01AtanDown ^ 2)) * q11EdgeS001G027082F01AtanH1)) = q11EdgeS001G027082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F01AtanDown ^ 2) 0 5 q11EdgeS001G027082F01AtanH1 q11EdgeS001G027082F01AtanH0 q11EdgeS001G027082F01AtanH1_exact hBridge33
theorem q11EdgeS001G027082F01AtanP0_exact : (q11EdgeS001G027082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G027082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G027082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7c53f9ea28db716c : q11EdgeS001G027082F01AtanP1 = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G027082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F01AtanP1_exact : (q11EdgeS001G027082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G027082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G027082F01AtanP1 = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7c53f9ea28db716c
  have hBridge2 : q11EdgeS001G027082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082F01AtanDown = N3.frac (33368585563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33368585563 : Int) * (33368585563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1113462502475252026969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanDown) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F01AtanDown ^ 2) = (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanDown) := pow_two q11EdgeS001G027082F01AtanDown
  have hBridge10 : (q11EdgeS001G027082F01AtanDown ^ 2) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1113462502475252026969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1113462502475252026969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F01AtanP0 * (q11EdgeS001G027082F01AtanDown ^ 2)) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1113462502475252026969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1113462502475252026969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F01AtanP0 * (q11EdgeS001G027082F01AtanDown ^ 2)) = q11EdgeS001G027082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F01AtanDown ^ 2) 0 q11EdgeS001G027082F01AtanP0 q11EdgeS001G027082F01AtanP1 q11EdgeS001G027082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_87ee151381734668 : q11EdgeS001G027082F01AtanP2 = N3.frac (1239798744418450626284812922014143103326961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G027082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F01AtanP2_exact : (q11EdgeS001G027082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G027082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G027082F01AtanP2 = N3.frac (1239798744418450626284812922014143103326961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_87ee151381734668
  have hBridge2 : q11EdgeS001G027082F01AtanP1 = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7c53f9ea28db716c
  have hBridge3 : q11EdgeS001G027082F01AtanDown = N3.frac (33368585563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33368585563 : Int) * (33368585563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1113462502475252026969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanDown) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F01AtanDown ^ 2) = (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanDown) := pow_two q11EdgeS001G027082F01AtanDown
  have hBridge10 : (q11EdgeS001G027082F01AtanDown ^ 2) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1113462502475252026969 : Int) * (1113462502475252026969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1239798744418450626284812922014143103326961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F01AtanP1 * (q11EdgeS001G027082F01AtanDown ^ 2)) = N3.frac (1239798744418450626284812922014143103326961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1239798744418450626284812922014143103326961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1239798744418450626284812922014143103326961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F01AtanP1 * (q11EdgeS001G027082F01AtanDown ^ 2)) = q11EdgeS001G027082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F01AtanDown ^ 2) 1 q11EdgeS001G027082F01AtanP1 q11EdgeS001G027082F01AtanP2 q11EdgeS001G027082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e6d5cb7eba8433b6 : q11EdgeS001G027082F01AtanP3 = N3.frac (1380469412525843435625044596012103510304667751058192222796811209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G027082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F01AtanP3_exact : (q11EdgeS001G027082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G027082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G027082F01AtanP3 = N3.frac (1380469412525843435625044596012103510304667751058192222796811209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e6d5cb7eba8433b6
  have hBridge2 : q11EdgeS001G027082F01AtanP2 = N3.frac (1239798744418450626284812922014143103326961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_87ee151381734668
  have hBridge3 : q11EdgeS001G027082F01AtanDown = N3.frac (33368585563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33368585563 : Int) * (33368585563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1113462502475252026969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanDown) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F01AtanDown ^ 2) = (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanDown) := pow_two q11EdgeS001G027082F01AtanDown
  have hBridge10 : (q11EdgeS001G027082F01AtanDown ^ 2) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1239798744418450626284812922014143103326961 : Int) * (1113462502475252026969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1380469412525843435625044596012103510304667751058192222796811209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F01AtanP2 * (q11EdgeS001G027082F01AtanDown ^ 2)) = N3.frac (1380469412525843435625044596012103510304667751058192222796811209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1380469412525843435625044596012103510304667751058192222796811209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1380469412525843435625044596012103510304667751058192222796811209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F01AtanP2 * (q11EdgeS001G027082F01AtanDown ^ 2)) = q11EdgeS001G027082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F01AtanDown ^ 2) 2 q11EdgeS001G027082F01AtanP2 q11EdgeS001G027082F01AtanP3 q11EdgeS001G027082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b337eed8ae5af2d2 : q11EdgeS001G027082F01AtanP4 = N3.frac (1537100926661566657962949820614361306582590063701701387424771394951801095306869495521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G027082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F01AtanP4_exact : (q11EdgeS001G027082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G027082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G027082F01AtanP4 = N3.frac (1537100926661566657962949820614361306582590063701701387424771394951801095306869495521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b337eed8ae5af2d2
  have hBridge2 : q11EdgeS001G027082F01AtanP3 = N3.frac (1380469412525843435625044596012103510304667751058192222796811209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e6d5cb7eba8433b6
  have hBridge3 : q11EdgeS001G027082F01AtanDown = N3.frac (33368585563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33368585563 : Int) * (33368585563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1113462502475252026969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanDown) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F01AtanDown ^ 2) = (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanDown) := pow_two q11EdgeS001G027082F01AtanDown
  have hBridge10 : (q11EdgeS001G027082F01AtanDown ^ 2) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1380469412525843435625044596012103510304667751058192222796811209 : Int) * (1113462502475252026969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1537100926661566657962949820614361306582590063701701387424771394951801095306869495521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F01AtanP3 * (q11EdgeS001G027082F01AtanDown ^ 2)) = N3.frac (1537100926661566657962949820614361306582590063701701387424771394951801095306869495521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1537100926661566657962949820614361306582590063701701387424771394951801095306869495521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1537100926661566657962949820614361306582590063701701387424771394951801095306869495521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F01AtanP3 * (q11EdgeS001G027082F01AtanDown ^ 2)) = q11EdgeS001G027082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F01AtanDown ^ 2) 3 q11EdgeS001G027082F01AtanP3 q11EdgeS001G027082F01AtanP4 q11EdgeS001G027082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ce71fa5ee623d81d : q11EdgeS001G027082F01AtanP5 = N3.frac (1711504244357616849267042099027716944308849953794334978679089709948644789439020490872194534358309716705849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G027082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F01AtanP5_exact : (q11EdgeS001G027082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G027082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G027082F01AtanP5 = N3.frac (1711504244357616849267042099027716944308849953794334978679089709948644789439020490872194534358309716705849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce71fa5ee623d81d
  have hBridge2 : q11EdgeS001G027082F01AtanP4 = N3.frac (1537100926661566657962949820614361306582590063701701387424771394951801095306869495521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b337eed8ae5af2d2
  have hBridge3 : q11EdgeS001G027082F01AtanDown = N3.frac (33368585563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33368585563 : Int) * (33368585563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1113462502475252026969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanDown) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F01AtanDown ^ 2) = (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanDown) := pow_two q11EdgeS001G027082F01AtanDown
  have hBridge10 : (q11EdgeS001G027082F01AtanDown ^ 2) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1537100926661566657962949820614361306582590063701701387424771394951801095306869495521 : Int) * (1113462502475252026969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1711504244357616849267042099027716944308849953794334978679089709948644789439020490872194534358309716705849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F01AtanP4 * (q11EdgeS001G027082F01AtanDown ^ 2)) = N3.frac (1711504244357616849267042099027716944308849953794334978679089709948644789439020490872194534358309716705849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1711504244357616849267042099027716944308849953794334978679089709948644789439020490872194534358309716705849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1711504244357616849267042099027716944308849953794334978679089709948644789439020490872194534358309716705849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F01AtanP4 * (q11EdgeS001G027082F01AtanDown ^ 2)) = q11EdgeS001G027082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F01AtanDown ^ 2) 4 q11EdgeS001G027082F01AtanP4 q11EdgeS001G027082F01AtanP5 q11EdgeS001G027082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b4642963df623b4c : q11EdgeS001G027082F01AtanP6 = N3.frac (1905695798919447301039241650651162575687905632189592448092175574688487101586918653271296581166264316829275632167340898788041681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G027082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F01AtanP6_exact : (q11EdgeS001G027082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G027082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G027082F01AtanP6 = N3.frac (1905695798919447301039241650651162575687905632189592448092175574688487101586918653271296581166264316829275632167340898788041681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b4642963df623b4c
  have hBridge2 : q11EdgeS001G027082F01AtanP5 = N3.frac (1711504244357616849267042099027716944308849953794334978679089709948644789439020490872194534358309716705849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce71fa5ee623d81d
  have hBridge3 : q11EdgeS001G027082F01AtanDown = N3.frac (33368585563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33368585563 : Int) * (33368585563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1113462502475252026969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanDown) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F01AtanDown ^ 2) = (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanDown) := pow_two q11EdgeS001G027082F01AtanDown
  have hBridge10 : (q11EdgeS001G027082F01AtanDown ^ 2) = N3.frac (1113462502475252026969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1711504244357616849267042099027716944308849953794334978679089709948644789439020490872194534358309716705849 : Int) * (1113462502475252026969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1905695798919447301039241650651162575687905632189592448092175574688487101586918653271296581166264316829275632167340898788041681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F01AtanP5 * (q11EdgeS001G027082F01AtanDown ^ 2)) = N3.frac (1905695798919447301039241650651162575687905632189592448092175574688487101586918653271296581166264316829275632167340898788041681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1905695798919447301039241650651162575687905632189592448092175574688487101586918653271296581166264316829275632167340898788041681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1905695798919447301039241650651162575687905632189592448092175574688487101586918653271296581166264316829275632167340898788041681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F01AtanP5 * (q11EdgeS001G027082F01AtanDown ^ 2)) = q11EdgeS001G027082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F01AtanDown ^ 2) 5 q11EdgeS001G027082F01AtanP5 q11EdgeS001G027082F01AtanP6 q11EdgeS001G027082F01AtanP5_exact hBridge19
def q11EdgeS001G027082F01AtanSeries : QI := ⟨((4690822804191552481186847584011400834947843616158537921179311892546431744318329293347198347026854444219902596961581073312992265124075173455451467992599155296477 : Rat) / (45045 * 2 ^ 520)), ((4690822804332171645076512741204406898215000454514863168906454342753759466475532572971778238303025662003401242259204823158732600283738358833633785211476836497187 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G027082F01AtanShifted : QI := ⟨((4690822804191552481186847584011400834947843616158537921179311892546431744318329293347198347026854444219902596961581073312992265124075173455451467992599155296477 : Rat) / (45045 * 2 ^ 520)), ((4690822804332171645076512741204406898215000454514863168906454342753759466475532572971778238303025662003401242259204823158732600283738358833633785211476836497187 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G027082F01AtanPositive : QI := ⟨((4542804251066012738101136069834165070066783313150405407995814095820940066989674465711315873410235312132292464308091034700093698463731804998442815072078792575927761686907718057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4542804251068694835815802954899138221269854070865494798586613365171844831214158667064810744035093019345754347716286755390212890892821090343594482039327628554474924558477030999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G027082F01AtanValue : QI := ⟨((1693750479497 : Rat) / 1099511627776), ((1693750479499 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2579493ff4f3f261 : q11EdgeS001G027082F01AtanSeries.lo = N3.frac (4690822804191552481186847584011400834947843616158537921179311892546431744318329293347198347026854444219902596961581073312992265124075173455451467992599155296477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4094e4ed3f55d628 : q11EdgeS001G027082F01AtanSeries.hi = N3.frac (4690822804332171645076512741204406898215000454514863168906454342753759466475532572971778238303025662003401242259204823158732600283738358833633785211476836497187) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F01AtanSeries_exact : atser q11EdgeS001G027082F01AtanRatio = q11EdgeS001G027082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G027082F01AtanRatio q11EdgeS001G027082F01AtanDown q11EdgeS001G027082F01AtanUp q11EdgeS001G027082F01AtanH0 q11EdgeS001G027082F01AtanP6 q11EdgeS001G027082F01AtanSeries
    q11EdgeS001G027082F01AtanDown_exact q11EdgeS001G027082F01AtanUp_exact q11EdgeS001G027082F01AtanH0_exact q11EdgeS001G027082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F01AtanDown = N3.frac (33368585563) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G027082F01AtanUp = N3.frac (8342146391) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G027082F01AtanH0 = N3.frac (8944750360215595894296768866013503182954529194769644118332744362256721774980783370243490370547792736626509171455655527810013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6f0ce28523ab6fb6
  have hBridge7 : q11EdgeS001G027082F01AtanP6 = N3.frac (1905695798919447301039241650651162575687905632189592448092175574688487101586918653271296581166264316829275632167340898788041681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b4642963df623b4c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (33368585563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33368585563 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G027082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (33368585563 : Int) * (8944750360215595894296768866013503182954529194769644118332744362256721774980783370243490370547792736626509171455655527810013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (298473667734529182725873235620006063673791050574052361837645877156569288320331502570737416573390597112911595261722278739982344798642319 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanH0) = N3.frac (298473667734529182725873235620006063673791050574052361837645877156569288320331502570737416573390597112911595261722278739982344798642319) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (33368585563 : Int) * (1905695798919447301039241650651162575687905632189592448092175574688487101586918653271296581166264316829275632167340898788041681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (63590373323293220209397353840386673072265342671988022642262396774811478920324968163203989820595865185191424795286829915398091833658851403 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanP6) = N3.frac (63590373323293220209397353840386673072265342671988022642262396774811478920324968163203989820595865185191424795286829915398091833658851403) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (63590373323293220209397353840386673072265342671988022642262396774811478920324968163203989820595865185191424795286829915398091833658851403 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (63590373323293220209397353840386673072265342671988022642262396774811478920324968163203989820595865185191424795286829915398091833658851403 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanP6) / (13 : Rat)) = N3.frac (63590373323293220209397353840386673072265342671988022642262396774811478920324968163203989820595865185191424795286829915398091833658851403) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((298473667734529182725873235620006063673791050574052361837645877156569288320331502570737416573390597112911595261722278739982344798642319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (63590373323293220209397353840386673072265342671988022642262396774811478920324968163203989820595865185191424795286829915398091833658851403 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4690822804191552481186847584011400834947843616158537921179311892546431744318329293347198347026854444219902596961581073312992265124075173455451467992599155296477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanH0) - ((q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanP6) / (13 : Rat))) = N3.frac (4690822804191552481186847584011400834947843616158537921179311892546431744318329293347198347026854444219902596961581073312992265124075173455451467992599155296477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((298473667734529182725873235620006063673791050574052361837645877156569288320331502570737416573390597112911595261722278739982344798642319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (63590373323293220209397353840386673072265342671988022642262396774811478920324968163203989820595865185191424795286829915398091833658851403 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4690822804191552481627528871141822850998967278272417565570110717263308741229207702996641895944706473590906246418310419046368838955412904769160244399854995519267 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanH0) + ((q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanP6) / (13 : Rat))) = N3.frac (4690822804191552481627528871141822850998967278272417565570110717263308741229207702996641895944706473590906246418310419046368838955412904769160244399854995519267) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8342146391 : Int) * 1099511627776 - (33368585563 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G027082F01AtanUp - q11EdgeS001G027082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4690822804191552481627528871141822850998967278272417565570110717263308741229207702996641895944706473590906246418310419046368838955412904769160244399854995519267 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4690822804332171645076512741204406898215000454514863168906454342753759466475532572971778238303025662003401242259204823158732600283738358833633785211476836497187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanH0) + ((q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G027082F01AtanUp - q11EdgeS001G027082F01AtanDown)) = N3.frac (4690822804332171645076512741204406898215000454514863168906454342753759466475532572971778238303025662003401242259204823158732600283738358833633785211476836497187) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G027082F01AtanSeries.lo = N3.frac (4690822804191552481186847584011400834947843616158537921179311892546431744318329293347198347026854444219902596961581073312992265124075173455451467992599155296477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2579493ff4f3f261
  have hBridge52 : q11EdgeS001G027082F01AtanSeries.hi = N3.frac (4690822804332171645076512741204406898215000454514863168906454342753759466475532572971778238303025662003401242259204823158732600283738358833633785211476836497187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4094e4ed3f55d628
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4690822804191552481186847584011400834947843616158537921179311892546431744318329293347198347026854444219902596961581073312992265124075173455451467992599155296477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4690822804191552481186847584011400834947843616158537921179311892546431744318329293347198347026854444219902596961581073312992265124075173455451467992599155296477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanH0) - ((q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanP6) / (13 : Rat))) = q11EdgeS001G027082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4690822804332171645076512741204406898215000454514863168906454342753759466475532572971778238303025662003401242259204823158732600283738358833633785211476836497187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4690822804332171645076512741204406898215000454514863168906454342753759466475532572971778238303025662003401242259204823158732600283738358833633785211476836497187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanH0) + ((q11EdgeS001G027082F01AtanDown * q11EdgeS001G027082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G027082F01AtanUp - q11EdgeS001G027082F01AtanDown)) = q11EdgeS001G027082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d7ad2f9271a162a8 : q11EdgeS001G027082F01AtanShifted.lo = N3.frac (4690822804191552481186847584011400834947843616158537921179311892546431744318329293347198347026854444219902596961581073312992265124075173455451467992599155296477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_483b68682d4c4c94 : q11EdgeS001G027082F01AtanShifted.hi = N3.frac (4690822804332171645076512741204406898215000454514863168906454342753759466475532572971778238303025662003401242259204823158732600283738358833633785211476836497187) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F01AtanShifted_exact : atanS q11EdgeS001G027082F01AtanReduced = q11EdgeS001G027082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G027082F01AtanReduced q11EdgeS001G027082F01AtanRatio q11EdgeS001G027082F01AtanIndex q11EdgeS001G027082F01AtanSeries q11EdgeS001G027082F01AtanShifted
    q11EdgeS001G027082F01AtanIndex_exact q11EdgeS001G027082F01AtanRatio_exact q11EdgeS001G027082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F01AtanSeries.lo = N3.frac (4690822804191552481186847584011400834947843616158537921179311892546431744318329293347198347026854444219902596961581073312992265124075173455451467992599155296477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2579493ff4f3f261
  have hBridge5 : q11EdgeS001G027082F01AtanSeries.hi = N3.frac (4690822804332171645076512741204406898215000454514863168906454342753759466475532572971778238303025662003401242259204823158732600283738358833633785211476836497187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4094e4ed3f55d628
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4690822804191552481186847584011400834947843616158537921179311892546431744318329293347198347026854444219902596961581073312992265124075173455451467992599155296477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4690822804191552481186847584011400834947843616158537921179311892546431744318329293347198347026854444219902596961581073312992265124075173455451467992599155296477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G027082F01AtanSeries.lo) = N3.frac (4690822804191552481186847584011400834947843616158537921179311892546431744318329293347198347026854444219902596961581073312992265124075173455451467992599155296477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4690822804332171645076512741204406898215000454514863168906454342753759466475532572971778238303025662003401242259204823158732600283738358833633785211476836497187 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4690822804332171645076512741204406898215000454514863168906454342753759466475532572971778238303025662003401242259204823158732600283738358833633785211476836497187 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G027082F01AtanSeries.hi) = N3.frac (4690822804332171645076512741204406898215000454514863168906454342753759466475532572971778238303025662003401242259204823158732600283738358833633785211476836497187) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G027082F01AtanShifted.lo = N3.frac (4690822804191552481186847584011400834947843616158537921179311892546431744318329293347198347026854444219902596961581073312992265124075173455451467992599155296477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7ad2f9271a162a8
  have hBridge17 : q11EdgeS001G027082F01AtanShifted.hi = N3.frac (4690822804332171645076512741204406898215000454514863168906454342753759466475532572971778238303025662003401242259204823158732600283738358833633785211476836497187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_483b68682d4c4c94
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (4690822804191552481186847584011400834947843616158537921179311892546431744318329293347198347026854444219902596961581073312992265124075173455451467992599155296477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4690822804191552481186847584011400834947843616158537921179311892546431744318329293347198347026854444219902596961581073312992265124075173455451467992599155296477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G027082F01AtanSeries.lo) = q11EdgeS001G027082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (4690822804332171645076512741204406898215000454514863168906454342753759466475532572971778238303025662003401242259204823158732600283738358833633785211476836497187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4690822804332171645076512741204406898215000454514863168906454342753759466475532572971778238303025662003401242259204823158732600283738358833633785211476836497187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G027082F01AtanSeries.hi) = q11EdgeS001G027082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G027082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_211f6cb283b5ca25 : q11EdgeS001G027082F01AtanPositive.lo = N3.frac (4542804251066012738101136069834165070066783313150405407995814095820940066989674465711315873410235312132292464308091034700093698463731804998442815072078792575927761686907718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1807423c2a2b3903 : q11EdgeS001G027082F01AtanPositive.hi = N3.frac (4542804251068694835815802954899138221269854070865494798586613365171844831214158667064810744035093019345754347716286755390212890892821090343594482039327628554474924558477030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F01AtanPositive_exact : atanP q11EdgeS001G027082F01AtanMagnitude = q11EdgeS001G027082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G027082F01AtanMagnitude q11EdgeS001G027082F01AtanReduced q11EdgeS001G027082F01AtanShifted q11EdgeS001G027082F01AtanPositive
    q11EdgeS001G027082F01AtanReduced_exact q11EdgeS001G027082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F01AtanMagnitude = N3.frac (1221882617724661314229) (37082367887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt7 : (1 : Int) * 37082367887500000000 < (1221882617724661314229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1184800249837161314228 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G027082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G027082F01AtanShifted.lo = N3.frac (4690822804191552481186847584011400834947843616158537921179311892546431744318329293347198347026854444219902596961581073312992265124075173455451467992599155296477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7ad2f9271a162a8
  have hBridge24 : q11EdgeS001G027082F01AtanShifted.hi = N3.frac (4690822804332171645076512741204406898215000454514863168906454342753759466475532572971778238303025662003401242259204823158732600283738358833633785211476836497187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_483b68682d4c4c94
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4690822804332171645076512741204406898215000454514863168906454342753759466475532572971778238303025662003401242259204823158732600283738358833633785211476836497187 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4542804251066012738101136069834165070066783313150405407995814095820940066989674465711315873410235312132292464308091034700093698463731804998442815072078792575927761686907718057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082F01AtanShifted.hi) = N3.frac (4542804251066012738101136069834165070066783313150405407995814095820940066989674465711315873410235312132292464308091034700093698463731804998442815072078792575927761686907718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4690822804191552481186847584011400834947843616158537921179311892546431744318329293347198347026854444219902596961581073312992265124075173455451467992599155296477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4542804251068694835815802954899138221269854070865494798586613365171844831214158667064810744035093019345754347716286755390212890892821090343594482039327628554474924558477030999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082F01AtanShifted.lo) = N3.frac (4542804251068694835815802954899138221269854070865494798586613365171844831214158667064810744035093019345754347716286755390212890892821090343594482039327628554474924558477030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G027082F01AtanPositive.lo = N3.frac (4542804251066012738101136069834165070066783313150405407995814095820940066989674465711315873410235312132292464308091034700093698463731804998442815072078792575927761686907718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_211f6cb283b5ca25
  have hBridge46 : q11EdgeS001G027082F01AtanPositive.hi = N3.frac (4542804251068694835815802954899138221269854070865494798586613365171844831214158667064810744035093019345754347716286755390212890892821090343594482039327628554474924558477030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1807423c2a2b3903
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4542804251066012738101136069834165070066783313150405407995814095820940066989674465711315873410235312132292464308091034700093698463731804998442815072078792575927761686907718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4542804251066012738101136069834165070066783313150405407995814095820940066989674465711315873410235312132292464308091034700093698463731804998442815072078792575927761686907718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082F01AtanShifted.hi) = q11EdgeS001G027082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4542804251068694835815802954899138221269854070865494798586613365171844831214158667064810744035093019345754347716286755390212890892821090343594482039327628554474924558477030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4542804251068694835815802954899138221269854070865494798586613365171844831214158667064810744035093019345754347716286755390212890892821090343594482039327628554474924558477030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082F01AtanShifted.lo) = q11EdgeS001G027082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G027082F01AtanValue_exact : atanI q11EdgeS001G027082F01AtanArgument = q11EdgeS001G027082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G027082F01AtanArgument q11EdgeS001G027082F01AtanMagnitude q11EdgeS001G027082F01AtanPositive q11EdgeS001G027082F01AtanValue
    q11EdgeS001G027082F01AtanMagnitude_exact q11EdgeS001G027082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F01AtanArgument = N3.frac (1221882617724661314229) (37082367887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt7 : (0 : Int) * 37082367887500000000 ≤ (1221882617724661314229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1221882617724661314229 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G027082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082F01AtanPositive.lo = N3.frac (4542804251066012738101136069834165070066783313150405407995814095820940066989674465711315873410235312132292464308091034700093698463731804998442815072078792575927761686907718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_211f6cb283b5ca25
  have hBridge10 : q11EdgeS001G027082F01AtanPositive.hi = N3.frac (4542804251068694835815802954899138221269854070865494798586613365171844831214158667064810744035093019345754347716286755390212890892821090343594482039327628554474924558477030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1807423c2a2b3903
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1693750479497 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4542804251066012738101136069834165070066783313150405407995814095820940066989674465711315873410235312132292464308091034700093698463731804998442815072078792575927761686907718057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2229742913430369748435985626357450012171885106076170560214152024212348139608431724304997046678820561739240159766255307178529371685481742569228688394791040960112748749737951232 rfl
  have hInt13 : (4542804251066012738101136069834165070066783313150405407995814095820940066989674465711315873410235312132292464308091034700093698463731804998442815072078792575927761686907718057 : Int) * 1099511627776 < ((1693750479497 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 719254685223264462258896971514534064060087713204026508631345169305458797572539582189340979497586493437993653964263560793674454736706408032514982110477797439887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G027082F01AtanPositive.lo) = N3.frac (1693750479497) 1099511627776 := root129_rdn_cert (1693750479497 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1693750479499 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4542804251068694835815802954899138221269854070865494798586613365171844831214158667064810744035093019345754347716286755390212890892821090343594482039327628554474924558477030999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2229742938884411925133236029509967480963558572633536464253419081510655706603948005014482927155106032838009861226131786372861128351544928727101945103147067065878453218101428223 rfl
  have hInt17 : (4542804251068694835815802954899138221269854070865494798586613365171844831214158667064810744035093019345754347716286755390212890892821090343594482039327628554474924558477030999 : Int) * 1099511627776 ≤ (1693750479499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 719254659769222285561646568362016595268414246646660604592078112007151230577023301479855099021301022339223952504387081599342698070643221874641725402121771334121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G027082F01AtanPositive.hi) = N3.frac (1693750479499) 1099511627776 := root129_rup_cert (1693750479499 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G027082F01AtanValue.lo = N3.frac (1693750479497) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G027082F01AtanValue.hi = N3.frac (1693750479499) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1693750479497 : Int) * 1099511627776 = (1693750479497 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G027082F01AtanPositive.lo) = q11EdgeS001G027082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1693750479499 : Int) * 1099511627776 = (1693750479499 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G027082F01AtanPositive.hi) = q11EdgeS001G027082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G027082F01 : EV := ⟨⟨((1749655782945 : Rat) / 1099511627776), ((1749655782951 : Rat) / 1099511627776)⟩, ⟨((2993579596091 : Rat) / 2199023255552), ((2993579596093 : Rat) / 2199023255552)⟩, ⟨((1693750479497 : Rat) / 1099511627776), ((1693750479499 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G027082F01AtU_exact : edge q11EdgeS001G027082F01U q11EdgeS001G027082Y = q11EdgeS001G027082F01 := by
  refine q11Edge082_exact q11EdgeS001G027082F01U q11EdgeS001G027082Y q11EdgeS001G027082F01LogArgument q11EdgeS001G027082F01AtanArgument q11EdgeS001G027082F01LogValue q11EdgeS001G027082F01AtanValue q11EdgeS001G027082F01
    q11EdgeS001G027082F01LogArgument_exact q11EdgeS001G027082F01AtanArgument_exact q11EdgeS001G027082F01LogValue_exact q11EdgeS001G027082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F01U = N3.frac (1221882617724661314229) (313339100403512605000) := rfl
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
  have hInt18 : (0 : Int) * 313339100403512605000 ≤ (1221882617724661314229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1221882617724661314229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G027082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62667820080702521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62667820080702520 rfl
  have hInt22 : (0 : Int) * 62667820080702521 ≤ (7416473577500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7416473577500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G027082F01LogValue.lo = N3.frac (2993579596091) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G027082F01LogValue.hi = N3.frac (2993579596093) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2993579596091 : Int) * (2199023255552 : Int) = (2993579596091 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F01LogValue.lo) = N3.frac (2993579596091) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2993579596093 : Int) * (2199023255552 : Int) = (2993579596093 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F01LogValue.hi) = N3.frac (2993579596093) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G027082F01AtanValue.lo = N3.frac (1693750479497) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G027082F01AtanValue.hi = N3.frac (1693750479499) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2993579596091 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (794556340539 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F01LogValue.lo) - (1 : Rat)) = N3.frac (794556340539) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1221882617724661314229 : Int) * (794556340539 : Int) * (689039968661067285503368232960000 : Int) = (970854581307520752526976610229431 : Int) * 313339100403512605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F01LogValue.lo) - (1 : Rat))) = N3.frac (970854581307520752526976610229431) (689039968661067285503368232960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7416473577500000 : Int) * (1693750479497 : Int) * (2153249902065835267198025728 : Int) = (392551739939607999703671875 : Int) * 62667820080702521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G027082Y * q11EdgeS001G027082F01AtanValue.lo) = N3.frac (392551739939607999703671875) (2153249902065835267198025728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((970854581307520752526976610229431 : Int) * 2153249902065835267198025728 + (392551739939607999703671875 : Int) * 689039968661067285503368232960000) * (689039968661067285503368232960000 : Int) = (1096471138088195312432151610229431 : Int) * 689039968661067285503368232960000 * 2153249902065835267198025728 := rfl
  have hBridge57 : ((q11EdgeS001G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F01AtanValue.lo)) = N3.frac (1096471138088195312432151610229431) (689039968661067285503368232960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2993579596093 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (794556340541 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F01LogValue.hi) - (1 : Rat)) = N3.frac (794556340541) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1221882617724661314229 : Int) * (794556340541 : Int) * (689039968661067285503368232960000 : Int) = (970854581309964517762425932857889 : Int) * 313339100403512605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F01LogValue.hi) - (1 : Rat))) = N3.frac (970854581309964517762425932857889) (689039968661067285503368232960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7416473577500000 : Int) * (1693750479499 : Int) * (2153249902065835267198025728 : Int) = (392551739940071529302265625 : Int) * 62667820080702521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G027082Y * q11EdgeS001G027082F01AtanValue.hi) = N3.frac (392551739940071529302265625) (2153249902065835267198025728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((970854581309964517762425932857889 : Int) * 2153249902065835267198025728 + (392551739940071529302265625 : Int) * 689039968661067285503368232960000) * (689039968661067285503368232960000 : Int) = (1096471138090787407139150932857889 : Int) * 689039968661067285503368232960000 * 2153249902065835267198025728 := rfl
  have hBridge77 : ((q11EdgeS001G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F01AtanValue.hi)) = N3.frac (1096471138090787407139150932857889) (689039968661067285503368232960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (689039968661067285503368232960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1749655782945 : Int) * 689039968661067285503368232960000 ≤ (1096471138088195312432151610229431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 676955865766312447111216765075456 rfl
  have hInt80 : (1096471138088195312432151610229431 : Int) * 1099511627776 < ((1749655782945 : Int)+1) * 689039968661067285503368232960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12084102894754838392151467884543 rfl
  have hBridge81 : (rdn ((q11EdgeS001G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F01AtanValue.lo))) = N3.frac (1749655782945) 1099511627776 := root129_rdn_cert (1749655782945 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (689039968661067285503368232960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1749655782951 : Int)-1) * 689039968661067285503368232960000 < (1096471138090787407139150932857889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81794293103355023339622041124863 rfl
  have hInt84 : (1096471138090787407139150932857889 : Int) * 1099511627776 ≤ (1749655782951 : Int) * 689039968661067285503368232960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 607245675557712262163746191835136 rfl
  have hBridge85 : (rup ((q11EdgeS001G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F01AtanValue.hi))) = N3.frac (1749655782951) 1099511627776 := root129_rup_cert (1749655782951 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G027082F01.g.lo = N3.frac (1749655782945) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1749655782945 : Int) * 1099511627776 = (1749655782945 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F01AtanValue.lo))) = q11EdgeS001G027082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G027082F01.g.hi = N3.frac (1749655782951) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1749655782951 : Int) * 1099511627776 = (1749655782951 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F01AtanValue.hi))) = q11EdgeS001G027082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G027082F01.l.lo = N3.frac (2993579596091) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2993579596091 : Int) * 2199023255552 = (2993579596091 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F01LogValue.lo) = q11EdgeS001G027082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G027082F01.l.hi = N3.frac (2993579596093) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2993579596093 : Int) * 2199023255552 = (2993579596093 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F01LogValue.hi) = q11EdgeS001G027082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G027082F01.a.lo = N3.frac (1693750479497) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1693750479497 : Int) * 1099511627776 = (1693750479497 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G027082F01AtanValue.lo = q11EdgeS001G027082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G027082F01.a.hi = N3.frac (1693750479499) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1693750479499 : Int) * 1099511627776 = (1693750479499 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G027082F01AtanValue.hi = q11EdgeS001G027082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G027082F01_exact : edge (q11EdgeS001G027082X + frequencyEdge 1) q11EdgeS001G027082Y = q11EdgeS001G027082F01 := by
  rw [q11EdgeS001G027082F01U_exact]
  exact q11EdgeS001G027082F01AtU_exact

end Li2Lean.P0.Q11Data
end
