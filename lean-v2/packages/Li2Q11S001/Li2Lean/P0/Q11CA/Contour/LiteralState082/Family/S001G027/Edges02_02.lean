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
def q11EdgeS001G027082P02U : Rat := ((595204416917636104229 : Rat) / 313339100403512605000)
def q11EdgeS001G027082P02LogArgument : Rat := ((355643399926407071090986420312576151684441 : Rat) / 98181391841682553141533422393886025000000)
def q11EdgeS001G027082P02AtanArgument : Rat := ((595204416917636104229 : Rat) / 37082367887500000000)
theorem q11EdgeS001G027082P02U_exact : q11EdgeS001G027082X - pinnedEdge 2 = q11EdgeS001G027082P02U := by
  have hBridge1 : q11EdgeS001G027082X = N3.frac (751873967119392406729) (313339100403512605000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751873967119392406729 : Int) * 32 - (16 : Int) * 313339100403512605000) * (313339100403512605000 : Int) = (595204416917636104229 : Int) * 313339100403512605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G027082X - pinnedEdge 2) = N3.frac (595204416917636104229) (313339100403512605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G027082P02U = N3.frac (595204416917636104229) (313339100403512605000) := rfl
  have hInt9 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (595204416917636104229 : Int) * 313339100403512605000 = (595204416917636104229 : Int) * 313339100403512605000 := rfl
  have hBridge12 : (q11EdgeS001G027082X - pinnedEdge 2) = q11EdgeS001G027082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G027082P02LogArgument_exact : q11EdgeS001G027082P02U ^ 2 + q11EdgeS001G027082Y ^ 2 = q11EdgeS001G027082P02LogArgument := by
  have hBridge1 : q11EdgeS001G027082P02U = N3.frac (595204416917636104229) (313339100403512605000) := rfl
  have hInt2 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595204416917636104229 : Int) * (595204416917636104229 : Int) * (98181391841682553141533422393886025000000 : Int) = (354268297918263179878330170312576151684441 : Int) * 313339100403512605000 * 313339100403512605000 := rfl
  have hBridge6 : (q11EdgeS001G027082P02U * q11EdgeS001G027082P02U) = N3.frac (354268297918263179878330170312576151684441) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P02U ^ 2) = (q11EdgeS001G027082P02U * q11EdgeS001G027082P02U) := pow_two q11EdgeS001G027082P02U
  have hBridge8 : (q11EdgeS001G027082P02U ^ 2) = N3.frac (354268297918263179878330170312576151684441) (98181391841682553141533422393886025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((354268297918263179878330170312576151684441 : Int) * 3927255673667302125661336895755441 + (55004080325755648506250000000000 : Int) * 98181391841682553141533422393886025000000) * (98181391841682553141533422393886025000000 : Int) = (355643399926407071090986420312576151684441 : Int) * 98181391841682553141533422393886025000000 * 3927255673667302125661336895755441 := rfl
  have hBridge21 : ((q11EdgeS001G027082P02U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = N3.frac (355643399926407071090986420312576151684441) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G027082P02LogArgument = N3.frac (355643399926407071090986420312576151684441) (98181391841682553141533422393886025000000) := rfl
  have hInt23 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (355643399926407071090986420312576151684441 : Int) * 98181391841682553141533422393886025000000 = (355643399926407071090986420312576151684441 : Int) * 98181391841682553141533422393886025000000 := rfl
  have hBridge26 : ((q11EdgeS001G027082P02U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = q11EdgeS001G027082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G027082P02AtanArgument_exact : q11EdgeS001G027082P02U / q11EdgeS001G027082Y = q11EdgeS001G027082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G027082P02U = N3.frac (595204416917636104229) (313339100403512605000) := rfl
  have hBridge2 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7416473577500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (595204416917636104229 : Int) * 62667820080702521 * (37082367887500000000 : Int) = (595204416917636104229 : Int) * 313339100403512605000 * (7416473577500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G027082P02U / q11EdgeS001G027082Y) = N3.frac (595204416917636104229) (37082367887500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G027082P02AtanArgument = N3.frac (595204416917636104229) (37082367887500000000) := rfl
  have hInt10 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (595204416917636104229 : Int) * 37082367887500000000 = (595204416917636104229 : Int) * 37082367887500000000 := rfl
  have hBridge13 : (q11EdgeS001G027082P02U / q11EdgeS001G027082Y) = q11EdgeS001G027082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G027082P02LogK : Int := 2
def q11EdgeS001G027082P02LogDown : Rat := ((497846442979 : Rat) / 549755813888)
def q11EdgeS001G027082P02LogUp : Rat := ((995692885959 : Rat) / 1099511627776)
def q11EdgeS001G027082P02LogY : Rat := ((-51909370909 : Rat) / 1047602256867)
theorem q11EdgeS001G027082P02LogK_exact : logRed q11EdgeS001G027082P02LogArgument = q11EdgeS001G027082P02LogK := by
  have hBridge1 : q11EdgeS001G027082P02LogArgument = N3.frac (355643399926407071090986420312576151684441) (98181391841682553141533422393886025000000) := rfl
  have hInt2 : (98181391841682553141533422393886025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-28503194131110939974443541440806337394839 : Int) * 355643399926407071090986420312576151684441 + (103247394230228175820278160810040327966622 : Int) * 98181391841682553141533422393886025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G027082P02LogArgument.num = (355643399926407071090986420312576151684441 : Int) ∧ q11EdgeS001G027082P02LogArgument.den = (98181391841682553141533422393886025000000 : Nat) := N3.canonical hInt2 (-28503194131110939974443541440806337394839) (103247394230228175820278160810040327966622) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 355643399926407071090986420312576151684441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (355643399926407071090986420312576151684441 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 355643399926407071090986420312576151684441 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (355643399926407071090986420312576151684441 : Int) * 1 * (392725567366730212566133689575544100000000 : Int) = (355643399926407071090986420312576151684441 : Int) * 98181391841682553141533422393886025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G027082P02LogArgument / pow2z (2 : Int)) = N3.frac (355643399926407071090986420312576151684441) (392725567366730212566133689575544100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (355643399926407071090986420312576151684441 : Int) * 3 ≤ (4 : Int) * 392725567366730212566133689575544100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 503972069687699636991575497364447944946677 rfl
  have hBridge42 : (q11EdgeS001G027082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (392725567366730212566133689575544100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392725567366730212566133689575544099999999 rfl
  have hInt45 : (2 : Int) * 392725567366730212566133689575544100000000 ≤ (355643399926407071090986420312576151684441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281479065045760788140691881786640255053323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G027082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G027082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G027082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 355643399926407071090986420312576151684441 : Int) - (Nat.log2 98181391841682553141533422393886025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G027082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G027082P02LogDown_exact : rdn (q11EdgeS001G027082P02LogArgument / pow2z q11EdgeS001G027082P02LogK) = q11EdgeS001G027082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G027082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G027082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P02LogArgument = N3.frac (355643399926407071090986420312576151684441) (98181391841682553141533422393886025000000) := rfl
  have hInt10 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392725567366730212566133689575544100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (355643399926407071090986420312576151684441 : Int) * 1 * (392725567366730212566133689575544100000000 : Int) = (355643399926407071090986420312576151684441 : Int) * 98181391841682553141533422393886025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P02LogArgument / pow2z q11EdgeS001G027082P02LogK) = N3.frac (355643399926407071090986420312576151684441) (392725567366730212566133689575544100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392725567366730212566133689575544100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (995692885958 : Int) * 392725567366730212566133689575544100000000 ≤ (355643399926407071090986420312576151684441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2245438482580891867910275417860402633216 rfl
  have hInt18 : (355643399926407071090986420312576151684441 : Int) * 1099511627776 < ((995692885958 : Int)+1) * 392725567366730212566133689575544100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390480128884149320698223414157683697366783 rfl
  have hBridge19 : (rdn (q11EdgeS001G027082P02LogArgument / pow2z q11EdgeS001G027082P02LogK)) = N3.frac (995692885958) 1099511627776 := root129_rdn_cert (995692885958 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082P02LogDown = N3.frac (497846442979) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (995692885958 : Int) * 549755813888 = (497846442979 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G027082P02LogArgument / pow2z q11EdgeS001G027082P02LogK)) = q11EdgeS001G027082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082P02LogUp_exact : rup (q11EdgeS001G027082P02LogArgument / pow2z q11EdgeS001G027082P02LogK) = q11EdgeS001G027082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G027082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G027082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P02LogArgument = N3.frac (355643399926407071090986420312576151684441) (98181391841682553141533422393886025000000) := rfl
  have hInt10 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392725567366730212566133689575544100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (355643399926407071090986420312576151684441 : Int) * 1 * (392725567366730212566133689575544100000000 : Int) = (355643399926407071090986420312576151684441 : Int) * 98181391841682553141533422393886025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P02LogArgument / pow2z q11EdgeS001G027082P02LogK) = N3.frac (355643399926407071090986420312576151684441) (392725567366730212566133689575544100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392725567366730212566133689575544100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((995692885959 : Int)-1) * 392725567366730212566133689575544100000000 < (355643399926407071090986420312576151684441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2245438482580891867910275417860402633215 rfl
  have hInt18 : (355643399926407071090986420312576151684441 : Int) * 1099511627776 ≤ (995692885959 : Int) * 392725567366730212566133689575544100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 390480128884149320698223414157683697366784 rfl
  have hBridge19 : (rup (q11EdgeS001G027082P02LogArgument / pow2z q11EdgeS001G027082P02LogK)) = N3.frac (995692885959) 1099511627776 := root129_rup_cert (995692885959 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082P02LogUp = N3.frac (995692885959) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (995692885959 : Int) * 1099511627776 = (995692885959 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G027082P02LogArgument / pow2z q11EdgeS001G027082P02LogK)) = q11EdgeS001G027082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082P02LogY_exact : logCoordinate q11EdgeS001G027082P02LogDown = q11EdgeS001G027082P02LogY := by
  have hBridge1 : q11EdgeS001G027082P02LogDown = N3.frac (497846442979) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((497846442979 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-51909370909 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G027082P02LogDown - (1 : Rat)) = N3.frac (-51909370909) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((497846442979 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1047602256867 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G027082P02LogDown + (1 : Rat)) = N3.frac (1047602256867) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-51909370909 : Int) * 549755813888 * (1047602256867 : Int) = (-51909370909 : Int) * 549755813888 * (1047602256867 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G027082P02LogDown - (1 : Rat)) / (q11EdgeS001G027082P02LogDown + (1 : Rat))) = N3.frac (-51909370909) (1047602256867) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G027082P02LogDown = ((q11EdgeS001G027082P02LogDown - (1 : Rat)) / (q11EdgeS001G027082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G027082P02LogDown = N3.frac (-51909370909) (1047602256867) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G027082P02LogY = N3.frac (-51909370909) (1047602256867) := rfl
  have hInt23 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-51909370909 : Int) * 1047602256867 = (-51909370909 : Int) * 1047602256867 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G027082P02LogDown = q11EdgeS001G027082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G027082P02LogH0 : Rat := ((55768390786038987106264474229037303502350632870462648840209148234661029260870240732753610685169962877707895637854011226948 : Rat) / 55722718772272221808070034859049546030543943509957386347283382459080532131524808472361158062982365973710431384606496010715)
def q11EdgeS001G027082P02LogH1 : Rat := ((16949567839336868191826239474128625601259940327746377207422099785152772895849690737998352370044193 : Rat) / 50773774193891500241853265426268759803747908287032370481736184594110244175723279550828648448274435)
def q11EdgeS001G027082P02LogH2 : Rat := ((9269131192667704368439478330874778451611128964815685143571187647698891808 : Rat) / 46264364027677172298090670516903816098506268070640459233944822211849671915)
def q11EdgeS001G027082P02LogH3 : Rat := ((1206746157784440250129004492020163879532220369685 : Rat) / 8431090313325323425905563316750900233175304453047)
def q11EdgeS001G027082P02LogH4 : Rat := ((122186127470855187420092 : Rat) / 1097470488592831848655689)
def q11EdgeS001G027082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082P02LogP1 : Rat := ((2694582788168135486281 : Rat) / 1097470488592831848655689)
def q11EdgeS001G027082P02LogP2 : Rat := ((7260776402291962918797855004602948339210961 : Rat) / 1204441473332189060843651902392985747596472064721)
def q11EdgeS001G027082P02LogP3 : Rat := ((19564763122353281202903910615012862836029687223878824267580326041 : Rat) / 1321838972219347779945447729054394745671607659161155978112709206052847769)
def q11EdgeS001G027082P02LogP4 : Rat := ((52718873964079820546218257997230340237142206922493186697837851990754944090132062543521 : Rat) / 1450679262682614292624379012179107422964225951058067728049605274117435547877807987166532812807841)
def q11EdgeS001G027082P02LogP5 : Rat := ((142055370395214728212105787244917848318312269488623576741927349211530095326926262817610508945812409060935401 : Rat) / 1592077679207777765944858138829987029444112671713068181350953784545158060900708813496033087513781884963155182417328457449)
def q11EdgeS001G027082P02LogP6 : Rat := ((382779956033794912984665267028701230801957576246158283207472997404719842512788655243356693565175094264471844790542452207862733681 : Rat) / 1747258268477901671955259133072987926352740559224603826205560078493376506550160049823886312826562409168415259517729310925689460168515714688277361)
theorem q11EdgeS001G027082P02LogH6_exact : hsum (q11EdgeS001G027082P02LogY ^ 2) 6 0 = q11EdgeS001G027082P02LogH6 := by
  have hBridge1 : q11EdgeS001G027082P02LogY = N3.frac (-51909370909) (1047602256867) := rfl
  have hInt2 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51909370909 : Int) * (-51909370909 : Int) * (1097470488592831848655689 : Int) = (2694582788168135486281 : Int) * 1047602256867 * 1047602256867 := rfl
  have hBridge6 : (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) = N3.frac (2694582788168135486281) (1097470488592831848655689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P02LogY ^ 2) = (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) := pow_two q11EdgeS001G027082P02LogY
  have hBridge8 : (q11EdgeS001G027082P02LogY ^ 2) = N3.frac (2694582788168135486281) (1097470488592831848655689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G027082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G027082P02LogH5_exact : hsum (q11EdgeS001G027082P02LogY ^ 2) 5 1 = q11EdgeS001G027082P02LogH5 := by
  have hBridge1 : q11EdgeS001G027082P02LogY = N3.frac (-51909370909) (1047602256867) := rfl
  have hInt2 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51909370909 : Int) * (-51909370909 : Int) * (1097470488592831848655689 : Int) = (2694582788168135486281 : Int) * 1047602256867 * 1047602256867 := rfl
  have hBridge6 : (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) = N3.frac (2694582788168135486281) (1097470488592831848655689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P02LogY ^ 2) = (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) := pow_two q11EdgeS001G027082P02LogY
  have hBridge8 : (q11EdgeS001G027082P02LogY ^ 2) = N3.frac (2694582788168135486281) (1097470488592831848655689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2694582788168135486281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1097470488592831848655689 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G027082P02LogY ^ 2) * q11EdgeS001G027082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082P02LogY ^ 2) * q11EdgeS001G027082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082P02LogY ^ 2) * q11EdgeS001G027082P02LogH6)) = q11EdgeS001G027082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P02LogY ^ 2) 5 0 q11EdgeS001G027082P02LogH6 q11EdgeS001G027082P02LogH5 q11EdgeS001G027082P02LogH6_exact hBridge32
theorem q11EdgeS001G027082P02LogH4_exact : hsum (q11EdgeS001G027082P02LogY ^ 2) 4 2 = q11EdgeS001G027082P02LogH4 := by
  have hBridge1 : q11EdgeS001G027082P02LogY = N3.frac (-51909370909) (1047602256867) := rfl
  have hInt2 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51909370909 : Int) * (-51909370909 : Int) * (1097470488592831848655689 : Int) = (2694582788168135486281 : Int) * 1047602256867 * 1047602256867 := rfl
  have hBridge6 : (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) = N3.frac (2694582788168135486281) (1097470488592831848655689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P02LogY ^ 2) = (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) := pow_two q11EdgeS001G027082P02LogY
  have hBridge8 : (q11EdgeS001G027082P02LogY ^ 2) = N3.frac (2694582788168135486281) (1097470488592831848655689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P02LogH4 = N3.frac (122186127470855187420092) (1097470488592831848655689) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2694582788168135486281 : Int) * (1 : Int) * (1097470488592831848655689 : Int) = (244962071651648680571 : Int) * 1097470488592831848655689 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G027082P02LogY ^ 2) * q11EdgeS001G027082P02LogH5) = N3.frac (244962071651648680571) (1097470488592831848655689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1097470488592831848655689 + (244962071651648680571 : Int) * 9) * (1097470488592831848655689 : Int) = (122186127470855187420092 : Int) * 9 * 1097470488592831848655689 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082P02LogY ^ 2) * q11EdgeS001G027082P02LogH5)) = N3.frac (122186127470855187420092) (1097470488592831848655689) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (122186127470855187420092 : Int) * 1097470488592831848655689 = (122186127470855187420092 : Int) * 1097470488592831848655689 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082P02LogY ^ 2) * q11EdgeS001G027082P02LogH5)) = q11EdgeS001G027082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P02LogY ^ 2) 4 1 q11EdgeS001G027082P02LogH5 q11EdgeS001G027082P02LogH4 q11EdgeS001G027082P02LogH5_exact hBridge32
theorem q11EdgeS001G027082P02LogH3_exact : hsum (q11EdgeS001G027082P02LogY ^ 2) 3 3 = q11EdgeS001G027082P02LogH3 := by
  have hBridge1 : q11EdgeS001G027082P02LogY = N3.frac (-51909370909) (1047602256867) := rfl
  have hInt2 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51909370909 : Int) * (-51909370909 : Int) * (1097470488592831848655689 : Int) = (2694582788168135486281 : Int) * 1047602256867 * 1047602256867 := rfl
  have hBridge6 : (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) = N3.frac (2694582788168135486281) (1097470488592831848655689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P02LogY ^ 2) = (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) := pow_two q11EdgeS001G027082P02LogY
  have hBridge8 : (q11EdgeS001G027082P02LogY ^ 2) = N3.frac (2694582788168135486281) (1097470488592831848655689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P02LogH3 = N3.frac (1206746157784440250129004492020163879532220369685) (8431090313325323425905563316750900233175304453047) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P02LogH4 = N3.frac (122186127470855187420092) (1097470488592831848655689) := rfl
  have hInt19 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1204441473332189060843651902392985747596472064721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2694582788168135486281 : Int) * (122186127470855187420092 : Int) * (1204441473332189060843651902392985747596472064721 : Int) = (329240636035884183621798518168304562249757852 : Int) * 1097470488592831848655689 * 1097470488592831848655689 := rfl
  have hBridge23 : ((q11EdgeS001G027082P02LogY ^ 2) * q11EdgeS001G027082P02LogH4) = N3.frac (329240636035884183621798518168304562249757852) (1204441473332189060843651902392985747596472064721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1204441473332189060843651902392985747596472064721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8431090313325323425905563316750900233175304453047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1204441473332189060843651902392985747596472064721 + (329240636035884183621798518168304562249757852 : Int) * 7) * (8431090313325323425905563316750900233175304453047 : Int) = (1206746157784440250129004492020163879532220369685 : Int) * 7 * 1204441473332189060843651902392985747596472064721 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082P02LogY ^ 2) * q11EdgeS001G027082P02LogH4)) = N3.frac (1206746157784440250129004492020163879532220369685) (8431090313325323425905563316750900233175304453047) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8431090313325323425905563316750900233175304453047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8431090313325323425905563316750900233175304453047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1206746157784440250129004492020163879532220369685 : Int) * 8431090313325323425905563316750900233175304453047 = (1206746157784440250129004492020163879532220369685 : Int) * 8431090313325323425905563316750900233175304453047 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082P02LogY ^ 2) * q11EdgeS001G027082P02LogH4)) = q11EdgeS001G027082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P02LogY ^ 2) 3 2 q11EdgeS001G027082P02LogH4 q11EdgeS001G027082P02LogH3 q11EdgeS001G027082P02LogH4_exact hBridge32
theorem q11EdgeS001G027082P02LogH2_exact : hsum (q11EdgeS001G027082P02LogY ^ 2) 2 4 = q11EdgeS001G027082P02LogH2 := by
  have hBridge1 : q11EdgeS001G027082P02LogY = N3.frac (-51909370909) (1047602256867) := rfl
  have hInt2 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51909370909 : Int) * (-51909370909 : Int) * (1097470488592831848655689 : Int) = (2694582788168135486281 : Int) * 1047602256867 * 1047602256867 := rfl
  have hBridge6 : (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) = N3.frac (2694582788168135486281) (1097470488592831848655689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P02LogY ^ 2) = (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) := pow_two q11EdgeS001G027082P02LogY
  have hBridge8 : (q11EdgeS001G027082P02LogY ^ 2) = N3.frac (2694582788168135486281) (1097470488592831848655689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P02LogH2 = N3.frac (9269131192667704368439478330874778451611128964815685143571187647698891808) (46264364027677172298090670516903816098506268070640459233944822211849671915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P02LogH3 = N3.frac (1206746157784440250129004492020163879532220369685) (8431090313325323425905563316750900233175304453047) := rfl
  have hInt19 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8431090313325323425905563316750900233175304453047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9252872805535434459618134103380763219701253614128091846788964442369934383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2694582788168135486281 : Int) * (1206746157784440250129004492020163879532220369685 : Int) * (9252872805535434459618134103380763219701253614128091846788964442369934383 : Int) = (3251677426453981764268845498803046381975070137518659356444641065791485 : Int) * 1097470488592831848655689 * 8431090313325323425905563316750900233175304453047 := rfl
  have hBridge23 : ((q11EdgeS001G027082P02LogY ^ 2) * q11EdgeS001G027082P02LogH3) = N3.frac (3251677426453981764268845498803046381975070137518659356444641065791485) (9252872805535434459618134103380763219701253614128091846788964442369934383) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9252872805535434459618134103380763219701253614128091846788964442369934383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46264364027677172298090670516903816098506268070640459233944822211849671915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9252872805535434459618134103380763219701253614128091846788964442369934383 + (3251677426453981764268845498803046381975070137518659356444641065791485 : Int) * 5) * (46264364027677172298090670516903816098506268070640459233944822211849671915 : Int) = (9269131192667704368439478330874778451611128964815685143571187647698891808 : Int) * 5 * 9252872805535434459618134103380763219701253614128091846788964442369934383 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082P02LogY ^ 2) * q11EdgeS001G027082P02LogH3)) = N3.frac (9269131192667704368439478330874778451611128964815685143571187647698891808) (46264364027677172298090670516903816098506268070640459233944822211849671915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46264364027677172298090670516903816098506268070640459233944822211849671915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46264364027677172298090670516903816098506268070640459233944822211849671915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9269131192667704368439478330874778451611128964815685143571187647698891808 : Int) * 46264364027677172298090670516903816098506268070640459233944822211849671915 = (9269131192667704368439478330874778451611128964815685143571187647698891808 : Int) * 46264364027677172298090670516903816098506268070640459233944822211849671915 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082P02LogY ^ 2) * q11EdgeS001G027082P02LogH3)) = q11EdgeS001G027082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P02LogY ^ 2) 2 3 q11EdgeS001G027082P02LogH3 q11EdgeS001G027082P02LogH2 q11EdgeS001G027082P02LogH3_exact hBridge32
theorem q11EdgeS001G027082P02LogH1_exact : hsum (q11EdgeS001G027082P02LogY ^ 2) 1 5 = q11EdgeS001G027082P02LogH1 := by
  have hBridge1 : q11EdgeS001G027082P02LogY = N3.frac (-51909370909) (1047602256867) := rfl
  have hInt2 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51909370909 : Int) * (-51909370909 : Int) * (1097470488592831848655689 : Int) = (2694582788168135486281 : Int) * 1047602256867 * 1047602256867 := rfl
  have hBridge6 : (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) = N3.frac (2694582788168135486281) (1097470488592831848655689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P02LogY ^ 2) = (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) := pow_two q11EdgeS001G027082P02LogY
  have hBridge8 : (q11EdgeS001G027082P02LogY ^ 2) = N3.frac (2694582788168135486281) (1097470488592831848655689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P02LogH1 = N3.frac (16949567839336868191826239474128625601259940327746377207422099785152772895849690737998352370044193) (50773774193891500241853265426268759803747908287032370481736184594110244175723279550828648448274435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P02LogH2 = N3.frac (9269131192667704368439478330874778451611128964815685143571187647698891808) (46264364027677172298090670516903816098506268070640459233944822211849671915) := rfl
  have hInt19 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46264364027677172298090670516903816098506268070640459233944822211849671915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50773774193891500241853265426268759803747908287032370481736184594110244175723279550828648448274435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2694582788168135486281 : Int) * (9269131192667704368439478330874778451611128964815685143571187647698891808 : Int) * (50773774193891500241853265426268759803747908287032370481736184594110244175723279550828648448274435 : Int) = (24976441373034777875150998705705666677304232068920380176704920449358170608597554388802887286048 : Int) * 1097470488592831848655689 * 46264364027677172298090670516903816098506268070640459233944822211849671915 := rfl
  have hBridge23 : ((q11EdgeS001G027082P02LogY ^ 2) * q11EdgeS001G027082P02LogH2) = N3.frac (24976441373034777875150998705705666677304232068920380176704920449358170608597554388802887286048) (50773774193891500241853265426268759803747908287032370481736184594110244175723279550828648448274435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50773774193891500241853265426268759803747908287032370481736184594110244175723279550828648448274435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50773774193891500241853265426268759803747908287032370481736184594110244175723279550828648448274435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50773774193891500241853265426268759803747908287032370481736184594110244175723279550828648448274435 + (24976441373034777875150998705705666677304232068920380176704920449358170608597554388802887286048 : Int) * 3) * (50773774193891500241853265426268759803747908287032370481736184594110244175723279550828648448274435 : Int) = (16949567839336868191826239474128625601259940327746377207422099785152772895849690737998352370044193 : Int) * 3 * 50773774193891500241853265426268759803747908287032370481736184594110244175723279550828648448274435 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082P02LogY ^ 2) * q11EdgeS001G027082P02LogH2)) = N3.frac (16949567839336868191826239474128625601259940327746377207422099785152772895849690737998352370044193) (50773774193891500241853265426268759803747908287032370481736184594110244175723279550828648448274435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50773774193891500241853265426268759803747908287032370481736184594110244175723279550828648448274435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50773774193891500241853265426268759803747908287032370481736184594110244175723279550828648448274435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16949567839336868191826239474128625601259940327746377207422099785152772895849690737998352370044193 : Int) * 50773774193891500241853265426268759803747908287032370481736184594110244175723279550828648448274435 = (16949567839336868191826239474128625601259940327746377207422099785152772895849690737998352370044193 : Int) * 50773774193891500241853265426268759803747908287032370481736184594110244175723279550828648448274435 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082P02LogY ^ 2) * q11EdgeS001G027082P02LogH2)) = q11EdgeS001G027082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P02LogY ^ 2) 1 4 q11EdgeS001G027082P02LogH2 q11EdgeS001G027082P02LogH1 q11EdgeS001G027082P02LogH2_exact hBridge32
theorem q11EdgeS001G027082P02LogH0_exact : hsum (q11EdgeS001G027082P02LogY ^ 2) 0 6 = q11EdgeS001G027082P02LogH0 := by
  have hBridge1 : q11EdgeS001G027082P02LogY = N3.frac (-51909370909) (1047602256867) := rfl
  have hInt2 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51909370909 : Int) * (-51909370909 : Int) * (1097470488592831848655689 : Int) = (2694582788168135486281 : Int) * 1047602256867 * 1047602256867 := rfl
  have hBridge6 : (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) = N3.frac (2694582788168135486281) (1097470488592831848655689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P02LogY ^ 2) = (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) := pow_two q11EdgeS001G027082P02LogY
  have hBridge8 : (q11EdgeS001G027082P02LogY ^ 2) = N3.frac (2694582788168135486281) (1097470488592831848655689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P02LogH0 = N3.frac (55768390786038987106264474229037303502350632870462648840209148234661029260870240732753610685169962877707895637854011226948) (55722718772272221808070034859049546030543943509957386347283382459080532131524808472361158062982365973710431384606496010715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P02LogH1 = N3.frac (16949567839336868191826239474128625601259940327746377207422099785152772895849690737998352370044193) (50773774193891500241853265426268759803747908287032370481736184594110244175723279550828648448274435) := rfl
  have hInt19 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50773774193891500241853265426268759803747908287032370481736184594110244175723279550828648448274435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55722718772272221808070034859049546030543943509957386347283382459080532131524808472361158062982365973710431384606496010715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2694582788168135486281 : Int) * (16949567839336868191826239474128625601259940327746377207422099785152772895849690737998352370044193 : Int) * (55722718772272221808070034859049546030543943509957386347283382459080532131524808472361158062982365973710431384606496010715 : Int) = (45672013766765298194439369987757471806689360505262492925765775580497129345432260392452622187596903997464253247515216233 : Int) * 1097470488592831848655689 * 50773774193891500241853265426268759803747908287032370481736184594110244175723279550828648448274435 := rfl
  have hBridge23 : ((q11EdgeS001G027082P02LogY ^ 2) * q11EdgeS001G027082P02LogH1) = N3.frac (45672013766765298194439369987757471806689360505262492925765775580497129345432260392452622187596903997464253247515216233) (55722718772272221808070034859049546030543943509957386347283382459080532131524808472361158062982365973710431384606496010715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55722718772272221808070034859049546030543943509957386347283382459080532131524808472361158062982365973710431384606496010715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55722718772272221808070034859049546030543943509957386347283382459080532131524808472361158062982365973710431384606496010715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55722718772272221808070034859049546030543943509957386347283382459080532131524808472361158062982365973710431384606496010715 + (45672013766765298194439369987757471806689360505262492925765775580497129345432260392452622187596903997464253247515216233 : Int) * 1) * (55722718772272221808070034859049546030543943509957386347283382459080532131524808472361158062982365973710431384606496010715 : Int) = (55768390786038987106264474229037303502350632870462648840209148234661029260870240732753610685169962877707895637854011226948 : Int) * 1 * 55722718772272221808070034859049546030543943509957386347283382459080532131524808472361158062982365973710431384606496010715 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082P02LogY ^ 2) * q11EdgeS001G027082P02LogH1)) = N3.frac (55768390786038987106264474229037303502350632870462648840209148234661029260870240732753610685169962877707895637854011226948) (55722718772272221808070034859049546030543943509957386347283382459080532131524808472361158062982365973710431384606496010715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55722718772272221808070034859049546030543943509957386347283382459080532131524808472361158062982365973710431384606496010715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55722718772272221808070034859049546030543943509957386347283382459080532131524808472361158062982365973710431384606496010715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55768390786038987106264474229037303502350632870462648840209148234661029260870240732753610685169962877707895637854011226948 : Int) * 55722718772272221808070034859049546030543943509957386347283382459080532131524808472361158062982365973710431384606496010715 = (55768390786038987106264474229037303502350632870462648840209148234661029260870240732753610685169962877707895637854011226948 : Int) * 55722718772272221808070034859049546030543943509957386347283382459080532131524808472361158062982365973710431384606496010715 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082P02LogY ^ 2) * q11EdgeS001G027082P02LogH1)) = q11EdgeS001G027082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P02LogY ^ 2) 0 5 q11EdgeS001G027082P02LogH1 q11EdgeS001G027082P02LogH0 q11EdgeS001G027082P02LogH1_exact hBridge32
theorem q11EdgeS001G027082P02LogP0_exact : (q11EdgeS001G027082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G027082P02LogP0 := by
  have hBridge1 : q11EdgeS001G027082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G027082P02LogP1_exact : (q11EdgeS001G027082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G027082P02LogP1 := by
  have hBridge1 : q11EdgeS001G027082P02LogP1 = N3.frac (2694582788168135486281) (1097470488592831848655689) := rfl
  have hBridge2 : q11EdgeS001G027082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082P02LogY = N3.frac (-51909370909) (1047602256867) := rfl
  have hInt4 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51909370909 : Int) * (-51909370909 : Int) * (1097470488592831848655689 : Int) = (2694582788168135486281 : Int) * 1047602256867 * 1047602256867 := rfl
  have hBridge8 : (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) = N3.frac (2694582788168135486281) (1097470488592831848655689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P02LogY ^ 2) = (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) := pow_two q11EdgeS001G027082P02LogY
  have hBridge10 : (q11EdgeS001G027082P02LogY ^ 2) = N3.frac (2694582788168135486281) (1097470488592831848655689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2694582788168135486281 : Int) * (1097470488592831848655689 : Int) = (2694582788168135486281 : Int) * 1 * 1097470488592831848655689 := rfl
  have hBridge15 : (q11EdgeS001G027082P02LogP0 * (q11EdgeS001G027082P02LogY ^ 2)) = N3.frac (2694582788168135486281) (1097470488592831848655689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2694582788168135486281 : Int) * 1097470488592831848655689 = (2694582788168135486281 : Int) * 1097470488592831848655689 := rfl
  have hBridge19 : (q11EdgeS001G027082P02LogP0 * (q11EdgeS001G027082P02LogY ^ 2)) = q11EdgeS001G027082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P02LogY ^ 2) 0 q11EdgeS001G027082P02LogP0 q11EdgeS001G027082P02LogP1 q11EdgeS001G027082P02LogP0_exact hBridge19
theorem q11EdgeS001G027082P02LogP2_exact : (q11EdgeS001G027082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G027082P02LogP2 := by
  have hBridge1 : q11EdgeS001G027082P02LogP2 = N3.frac (7260776402291962918797855004602948339210961) (1204441473332189060843651902392985747596472064721) := rfl
  have hBridge2 : q11EdgeS001G027082P02LogP1 = N3.frac (2694582788168135486281) (1097470488592831848655689) := rfl
  have hBridge3 : q11EdgeS001G027082P02LogY = N3.frac (-51909370909) (1047602256867) := rfl
  have hInt4 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51909370909 : Int) * (-51909370909 : Int) * (1097470488592831848655689 : Int) = (2694582788168135486281 : Int) * 1047602256867 * 1047602256867 := rfl
  have hBridge8 : (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) = N3.frac (2694582788168135486281) (1097470488592831848655689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P02LogY ^ 2) = (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) := pow_two q11EdgeS001G027082P02LogY
  have hBridge10 : (q11EdgeS001G027082P02LogY ^ 2) = N3.frac (2694582788168135486281) (1097470488592831848655689) := hBridge9.trans hBridge8
  have hInt11 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1204441473332189060843651902392985747596472064721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2694582788168135486281 : Int) * (2694582788168135486281 : Int) * (1204441473332189060843651902392985747596472064721 : Int) = (7260776402291962918797855004602948339210961 : Int) * 1097470488592831848655689 * 1097470488592831848655689 := rfl
  have hBridge15 : (q11EdgeS001G027082P02LogP1 * (q11EdgeS001G027082P02LogY ^ 2)) = N3.frac (7260776402291962918797855004602948339210961) (1204441473332189060843651902392985747596472064721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1204441473332189060843651902392985747596472064721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1204441473332189060843651902392985747596472064721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7260776402291962918797855004602948339210961 : Int) * 1204441473332189060843651902392985747596472064721 = (7260776402291962918797855004602948339210961 : Int) * 1204441473332189060843651902392985747596472064721 := rfl
  have hBridge19 : (q11EdgeS001G027082P02LogP1 * (q11EdgeS001G027082P02LogY ^ 2)) = q11EdgeS001G027082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P02LogY ^ 2) 1 q11EdgeS001G027082P02LogP1 q11EdgeS001G027082P02LogP2 q11EdgeS001G027082P02LogP1_exact hBridge19
theorem q11EdgeS001G027082P02LogP3_exact : (q11EdgeS001G027082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G027082P02LogP3 := by
  have hBridge1 : q11EdgeS001G027082P02LogP3 = N3.frac (19564763122353281202903910615012862836029687223878824267580326041) (1321838972219347779945447729054394745671607659161155978112709206052847769) := rfl
  have hBridge2 : q11EdgeS001G027082P02LogP2 = N3.frac (7260776402291962918797855004602948339210961) (1204441473332189060843651902392985747596472064721) := rfl
  have hBridge3 : q11EdgeS001G027082P02LogY = N3.frac (-51909370909) (1047602256867) := rfl
  have hInt4 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51909370909 : Int) * (-51909370909 : Int) * (1097470488592831848655689 : Int) = (2694582788168135486281 : Int) * 1047602256867 * 1047602256867 := rfl
  have hBridge8 : (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) = N3.frac (2694582788168135486281) (1097470488592831848655689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P02LogY ^ 2) = (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) := pow_two q11EdgeS001G027082P02LogY
  have hBridge10 : (q11EdgeS001G027082P02LogY ^ 2) = N3.frac (2694582788168135486281) (1097470488592831848655689) := hBridge9.trans hBridge8
  have hInt11 : (1204441473332189060843651902392985747596472064721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1321838972219347779945447729054394745671607659161155978112709206052847769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7260776402291962918797855004602948339210961 : Int) * (2694582788168135486281 : Int) * (1321838972219347779945447729054394745671607659161155978112709206052847769 : Int) = (19564763122353281202903910615012862836029687223878824267580326041 : Int) * 1204441473332189060843651902392985747596472064721 * 1097470488592831848655689 := rfl
  have hBridge15 : (q11EdgeS001G027082P02LogP2 * (q11EdgeS001G027082P02LogY ^ 2)) = N3.frac (19564763122353281202903910615012862836029687223878824267580326041) (1321838972219347779945447729054394745671607659161155978112709206052847769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1321838972219347779945447729054394745671607659161155978112709206052847769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1321838972219347779945447729054394745671607659161155978112709206052847769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19564763122353281202903910615012862836029687223878824267580326041 : Int) * 1321838972219347779945447729054394745671607659161155978112709206052847769 = (19564763122353281202903910615012862836029687223878824267580326041 : Int) * 1321838972219347779945447729054394745671607659161155978112709206052847769 := rfl
  have hBridge19 : (q11EdgeS001G027082P02LogP2 * (q11EdgeS001G027082P02LogY ^ 2)) = q11EdgeS001G027082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P02LogY ^ 2) 2 q11EdgeS001G027082P02LogP2 q11EdgeS001G027082P02LogP3 q11EdgeS001G027082P02LogP2_exact hBridge19
theorem q11EdgeS001G027082P02LogP4_exact : (q11EdgeS001G027082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G027082P02LogP4 := by
  have hBridge1 : q11EdgeS001G027082P02LogP4 = N3.frac (52718873964079820546218257997230340237142206922493186697837851990754944090132062543521) (1450679262682614292624379012179107422964225951058067728049605274117435547877807987166532812807841) := rfl
  have hBridge2 : q11EdgeS001G027082P02LogP3 = N3.frac (19564763122353281202903910615012862836029687223878824267580326041) (1321838972219347779945447729054394745671607659161155978112709206052847769) := rfl
  have hBridge3 : q11EdgeS001G027082P02LogY = N3.frac (-51909370909) (1047602256867) := rfl
  have hInt4 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51909370909 : Int) * (-51909370909 : Int) * (1097470488592831848655689 : Int) = (2694582788168135486281 : Int) * 1047602256867 * 1047602256867 := rfl
  have hBridge8 : (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) = N3.frac (2694582788168135486281) (1097470488592831848655689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P02LogY ^ 2) = (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) := pow_two q11EdgeS001G027082P02LogY
  have hBridge10 : (q11EdgeS001G027082P02LogY ^ 2) = N3.frac (2694582788168135486281) (1097470488592831848655689) := hBridge9.trans hBridge8
  have hInt11 : (1321838972219347779945447729054394745671607659161155978112709206052847769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1450679262682614292624379012179107422964225951058067728049605274117435547877807987166532812807841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19564763122353281202903910615012862836029687223878824267580326041 : Int) * (2694582788168135486281 : Int) * (1450679262682614292624379012179107422964225951058067728049605274117435547877807987166532812807841 : Int) = (52718873964079820546218257997230340237142206922493186697837851990754944090132062543521 : Int) * 1321838972219347779945447729054394745671607659161155978112709206052847769 * 1097470488592831848655689 := rfl
  have hBridge15 : (q11EdgeS001G027082P02LogP3 * (q11EdgeS001G027082P02LogY ^ 2)) = N3.frac (52718873964079820546218257997230340237142206922493186697837851990754944090132062543521) (1450679262682614292624379012179107422964225951058067728049605274117435547877807987166532812807841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1450679262682614292624379012179107422964225951058067728049605274117435547877807987166532812807841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1450679262682614292624379012179107422964225951058067728049605274117435547877807987166532812807841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52718873964079820546218257997230340237142206922493186697837851990754944090132062543521 : Int) * 1450679262682614292624379012179107422964225951058067728049605274117435547877807987166532812807841 = (52718873964079820546218257997230340237142206922493186697837851990754944090132062543521 : Int) * 1450679262682614292624379012179107422964225951058067728049605274117435547877807987166532812807841 := rfl
  have hBridge19 : (q11EdgeS001G027082P02LogP3 * (q11EdgeS001G027082P02LogY ^ 2)) = q11EdgeS001G027082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P02LogY ^ 2) 3 q11EdgeS001G027082P02LogP3 q11EdgeS001G027082P02LogP4 q11EdgeS001G027082P02LogP3_exact hBridge19
theorem q11EdgeS001G027082P02LogP5_exact : (q11EdgeS001G027082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G027082P02LogP5 := by
  have hBridge1 : q11EdgeS001G027082P02LogP5 = N3.frac (142055370395214728212105787244917848318312269488623576741927349211530095326926262817610508945812409060935401) (1592077679207777765944858138829987029444112671713068181350953784545158060900708813496033087513781884963155182417328457449) := rfl
  have hBridge2 : q11EdgeS001G027082P02LogP4 = N3.frac (52718873964079820546218257997230340237142206922493186697837851990754944090132062543521) (1450679262682614292624379012179107422964225951058067728049605274117435547877807987166532812807841) := rfl
  have hBridge3 : q11EdgeS001G027082P02LogY = N3.frac (-51909370909) (1047602256867) := rfl
  have hInt4 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51909370909 : Int) * (-51909370909 : Int) * (1097470488592831848655689 : Int) = (2694582788168135486281 : Int) * 1047602256867 * 1047602256867 := rfl
  have hBridge8 : (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) = N3.frac (2694582788168135486281) (1097470488592831848655689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P02LogY ^ 2) = (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) := pow_two q11EdgeS001G027082P02LogY
  have hBridge10 : (q11EdgeS001G027082P02LogY ^ 2) = N3.frac (2694582788168135486281) (1097470488592831848655689) := hBridge9.trans hBridge8
  have hInt11 : (1450679262682614292624379012179107422964225951058067728049605274117435547877807987166532812807841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1592077679207777765944858138829987029444112671713068181350953784545158060900708813496033087513781884963155182417328457449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52718873964079820546218257997230340237142206922493186697837851990754944090132062543521 : Int) * (2694582788168135486281 : Int) * (1592077679207777765944858138829987029444112671713068181350953784545158060900708813496033087513781884963155182417328457449 : Int) = (142055370395214728212105787244917848318312269488623576741927349211530095326926262817610508945812409060935401 : Int) * 1450679262682614292624379012179107422964225951058067728049605274117435547877807987166532812807841 * 1097470488592831848655689 := rfl
  have hBridge15 : (q11EdgeS001G027082P02LogP4 * (q11EdgeS001G027082P02LogY ^ 2)) = N3.frac (142055370395214728212105787244917848318312269488623576741927349211530095326926262817610508945812409060935401) (1592077679207777765944858138829987029444112671713068181350953784545158060900708813496033087513781884963155182417328457449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1592077679207777765944858138829987029444112671713068181350953784545158060900708813496033087513781884963155182417328457449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1592077679207777765944858138829987029444112671713068181350953784545158060900708813496033087513781884963155182417328457449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (142055370395214728212105787244917848318312269488623576741927349211530095326926262817610508945812409060935401 : Int) * 1592077679207777765944858138829987029444112671713068181350953784545158060900708813496033087513781884963155182417328457449 = (142055370395214728212105787244917848318312269488623576741927349211530095326926262817610508945812409060935401 : Int) * 1592077679207777765944858138829987029444112671713068181350953784545158060900708813496033087513781884963155182417328457449 := rfl
  have hBridge19 : (q11EdgeS001G027082P02LogP4 * (q11EdgeS001G027082P02LogY ^ 2)) = q11EdgeS001G027082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P02LogY ^ 2) 4 q11EdgeS001G027082P02LogP4 q11EdgeS001G027082P02LogP5 q11EdgeS001G027082P02LogP4_exact hBridge19
theorem q11EdgeS001G027082P02LogP6_exact : (q11EdgeS001G027082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G027082P02LogP6 := by
  have hBridge1 : q11EdgeS001G027082P02LogP6 = N3.frac (382779956033794912984665267028701230801957576246158283207472997404719842512788655243356693565175094264471844790542452207862733681) (1747258268477901671955259133072987926352740559224603826205560078493376506550160049823886312826562409168415259517729310925689460168515714688277361) := rfl
  have hBridge2 : q11EdgeS001G027082P02LogP5 = N3.frac (142055370395214728212105787244917848318312269488623576741927349211530095326926262817610508945812409060935401) (1592077679207777765944858138829987029444112671713068181350953784545158060900708813496033087513781884963155182417328457449) := rfl
  have hBridge3 : q11EdgeS001G027082P02LogY = N3.frac (-51909370909) (1047602256867) := rfl
  have hInt4 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51909370909 : Int) * (-51909370909 : Int) * (1097470488592831848655689 : Int) = (2694582788168135486281 : Int) * 1047602256867 * 1047602256867 := rfl
  have hBridge8 : (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) = N3.frac (2694582788168135486281) (1097470488592831848655689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P02LogY ^ 2) = (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) := pow_two q11EdgeS001G027082P02LogY
  have hBridge10 : (q11EdgeS001G027082P02LogY ^ 2) = N3.frac (2694582788168135486281) (1097470488592831848655689) := hBridge9.trans hBridge8
  have hInt11 : (1592077679207777765944858138829987029444112671713068181350953784545158060900708813496033087513781884963155182417328457449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1747258268477901671955259133072987926352740559224603826205560078493376506550160049823886312826562409168415259517729310925689460168515714688277361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (142055370395214728212105787244917848318312269488623576741927349211530095326926262817610508945812409060935401 : Int) * (2694582788168135486281 : Int) * (1747258268477901671955259133072987926352740559224603826205560078493376506550160049823886312826562409168415259517729310925689460168515714688277361 : Int) = (382779956033794912984665267028701230801957576246158283207472997404719842512788655243356693565175094264471844790542452207862733681 : Int) * 1592077679207777765944858138829987029444112671713068181350953784545158060900708813496033087513781884963155182417328457449 * 1097470488592831848655689 := rfl
  have hBridge15 : (q11EdgeS001G027082P02LogP5 * (q11EdgeS001G027082P02LogY ^ 2)) = N3.frac (382779956033794912984665267028701230801957576246158283207472997404719842512788655243356693565175094264471844790542452207862733681) (1747258268477901671955259133072987926352740559224603826205560078493376506550160049823886312826562409168415259517729310925689460168515714688277361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1747258268477901671955259133072987926352740559224603826205560078493376506550160049823886312826562409168415259517729310925689460168515714688277361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1747258268477901671955259133072987926352740559224603826205560078493376506550160049823886312826562409168415259517729310925689460168515714688277361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (382779956033794912984665267028701230801957576246158283207472997404719842512788655243356693565175094264471844790542452207862733681 : Int) * 1747258268477901671955259133072987926352740559224603826205560078493376506550160049823886312826562409168415259517729310925689460168515714688277361 = (382779956033794912984665267028701230801957576246158283207472997404719842512788655243356693565175094264471844790542452207862733681 : Int) * 1747258268477901671955259133072987926352740559224603826205560078493376506550160049823886312826562409168415259517729310925689460168515714688277361 := rfl
  have hBridge19 : (q11EdgeS001G027082P02LogP5 * (q11EdgeS001G027082P02LogY ^ 2)) = q11EdgeS001G027082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P02LogY ^ 2) 5 q11EdgeS001G027082P02LogP5 q11EdgeS001G027082P02LogP6 q11EdgeS001G027082P02LogP5_exact hBridge19
def q11EdgeS001G027082P02LogPositive : QI := ⟨((353798608107 : Rat) / 274877906944), ((707597216215 : Rat) / 549755813888)⟩
theorem q11EdgeS001G027082P02LogPositive_exact : logPos q11EdgeS001G027082P02LogArgument q11EdgeS001G027082P02LogK = q11EdgeS001G027082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G027082P02LogArgument q11EdgeS001G027082P02LogK q11EdgeS001G027082P02LogDown q11EdgeS001G027082P02LogUp q11EdgeS001G027082P02LogY q11EdgeS001G027082P02LogH0 q11EdgeS001G027082P02LogP6 q11EdgeS001G027082P02LogPositive
    q11EdgeS001G027082P02LogDown_exact q11EdgeS001G027082P02LogUp_exact q11EdgeS001G027082P02LogY_exact q11EdgeS001G027082P02LogH0_exact q11EdgeS001G027082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P02LogDown = N3.frac (497846442979) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G027082P02LogUp = N3.frac (995692885959) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G027082P02LogY = N3.frac (-51909370909) (1047602256867) := rfl
  have hBridge7 : q11EdgeS001G027082P02LogH0 = N3.frac (55768390786038987106264474229037303502350632870462648840209148234661029260870240732753610685169962877707895637854011226948) (55722718772272221808070034859049546030543943509957386347283382459080532131524808472361158062982365973710431384606496010715) := rfl
  have hBridge8 : q11EdgeS001G027082P02LogP6 = N3.frac (382779956033794912984665267028701230801957576246158283207472997404719842512788655243356693565175094264471844790542452207862733681) (1747258268477901671955259133072987926352740559224603826205560078493376506550160049823886312826562409168415259517729310925689460168515714688277361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (497846442979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 497846442978 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G027082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1047602256867 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047602256866 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-51909370909 : Int) * 1 < (0 : Int) * 1047602256867 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51909370908 rfl
  have hBridge16 : q11EdgeS001G027082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G027082P02LogY) = N3.frac (51909370909) (1047602256867) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51909370909) (1047602256867))
  have hInt18 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (55722718772272221808070034859049546030543943509957386347283382459080532131524808472361158062982365973710431384606496010715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58375245944597526987826583831935666660169636536649515424410724898538285738688699433645471779090040722882395908453912903533866214329905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-51909370909 : Int) * (55768390786038987106264474229037303502350632870462648840209148234661029260870240732753610685169962877707895637854011226948 : Int) * (58375245944597526987826583831935666660169636536649515424410724898538285738688699433645471779090040722882395908453912903533866214329905 : Int) = (-2894902082310555840633751190204969205500723755043732989077035348847981937790215446316627121965473228724700162423227009573093908055732 : Int) * 1047602256867 * 55722718772272221808070034859049546030543943509957386347283382459080532131524808472361158062982365973710431384606496010715 := rfl
  have hBridge22 : (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogH0) = N3.frac (-2894902082310555840633751190204969205500723755043732989077035348847981937790215446316627121965473228724700162423227009573093908055732) (58375245944597526987826583831935666660169636536649515424410724898538285738688699433645471779090040722882395908453912903533866214329905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (58375245944597526987826583831935666660169636536649515424410724898538285738688699433645471779090040722882395908453912903533866214329905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58375245944597526987826583831935666660169636536649515424410724898538285738688699433645471779090040722882395908453912903533866214329905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2894902082310555840633751190204969205500723755043732989077035348847981937790215446316627121965473228724700162423227009573093908055732 : Int) * (58375245944597526987826583831935666660169636536649515424410724898538285738688699433645471779090040722882395908453912903533866214329905 : Int) = (-5789804164621111681267502380409938411001447510087465978154070697695963875580430892633254243930946457449400324846454019146187816111464 : Int) * 1 * 58375245944597526987826583831935666660169636536649515424410724898538285738688699433645471779090040722882395908453912903533866214329905 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogH0)) = N3.frac (-5789804164621111681267502380409938411001447510087465978154070697695963875580430892633254243930946457449400324846454019146187816111464) (58375245944597526987826583831935666660169636536649515424410724898538285738688699433645471779090040722882395908453912903533866214329905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1747258268477901671955259133072987926352740559224603826205560078493376506550160049823886312826562409168415259517729310925689460168515714688277361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1830431705386976396456842148457076032682173393774222643886908175293418897373103876535564467201937949790256518564614728124949039400531964844994824772062887987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51909370909 : Int) * (382779956033794912984665267028701230801957576246158283207472997404719842512788655243356693565175094264471844790542452207862733681 : Int) * (1830431705386976396456842148457076032682173393774222643886908175293418897373103876535564467201937949790256518564614728124949039400531964844994824772062887987 : Int) = (19869866714288972676958369575402380538243631348644478209339382022883596692228412880954730264462527533703507532219747566968352608805715886029 : Int) * 1047602256867 * 1747258268477901671955259133072987926352740559224603826205560078493376506550160049823886312826562409168415259517729310925689460168515714688277361 := rfl
  have hBridge32 : ((-q11EdgeS001G027082P02LogY) * q11EdgeS001G027082P02LogP6) = N3.frac (19869866714288972676958369575402380538243631348644478209339382022883596692228412880954730264462527533703507532219747566968352608805715886029) (1830431705386976396456842148457076032682173393774222643886908175293418897373103876535564467201937949790256518564614728124949039400531964844994824772062887987) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1047602256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-51909370909 : Int) * (-51909370909 : Int) * (1097470488592831848655689 : Int) = (2694582788168135486281 : Int) * 1047602256867 * 1047602256867 := rfl
  have hBridge37 : (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) = N3.frac (2694582788168135486281) (1097470488592831848655689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G027082P02LogY ^ 2) = (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogY) := pow_two q11EdgeS001G027082P02LogY
  have hBridge39 : (q11EdgeS001G027082P02LogY ^ 2) = N3.frac (2694582788168135486281) (1097470488592831848655689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1097470488592831848655689 - (2694582788168135486281 : Int) * 1) * (1097470488592831848655689 : Int) = (1094775905804663713169408 : Int) * 1 * 1097470488592831848655689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G027082P02LogY ^ 2)) = N3.frac (1094775905804663713169408) (1097470488592831848655689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1830431705386976396456842148457076032682173393774222643886908175293418897373103876535564467201937949790256518564614728124949039400531964844994824772062887987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1097470488592831848655689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1825937507301907989366201266265438856226582534818128722273645368284603165417698622700056553255519915712421405765536229216344590152499365753395582053556158464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1094775905804663713169408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (19869866714288972676958369575402380538243631348644478209339382022883596692228412880954730264462527533703507532219747566968352608805715886029 : Int) * 1097470488592831848655689 * (1825937507301907989366201266265438856226582534818128722273645368284603165417698622700056553255519915712421405765536229216344590152499365753395582053556158464 : Int) = (19869866714288972676958369575402380538243631348644478209339382022883596692228412880954730264462527533703507532219747566968352608805715886029 : Int) * 1830431705386976396456842148457076032682173393774222643886908175293418897373103876535564467201937949790256518564614728124949039400531964844994824772062887987 * (1094775905804663713169408 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G027082P02LogY) * q11EdgeS001G027082P02LogP6) / ((1 : Rat) - (q11EdgeS001G027082P02LogY ^ 2))) = N3.frac (19869866714288972676958369575402380538243631348644478209339382022883596692228412880954730264462527533703507532219747566968352608805715886029) (1825937507301907989366201266265438856226582534818128722273645368284603165417698622700056553255519915712421405765536229216344590152499365753395582053556158464) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1825937507301907989366201266265438856226582534818128722273645368284603165417698622700056553255519915712421405765536229216344590152499365753395582053556158464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (912968753650953994683100633132719428113291267409064361136822684142301582708849311350028276627759957856210702882768114608172295076249682876697791026778079232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (19869866714288972676958369575402380538243631348644478209339382022883596692228412880954730264462527533703507532219747566968352608805715886029 : Int) * (912968753650953994683100633132719428113291267409064361136822684142301582708849311350028276627759957856210702882768114608172295076249682876697791026778079232 : Int) = (19869866714288972676958369575402380538243631348644478209339382022883596692228412880954730264462527533703507532219747566968352608805715886029 : Int) * 1 * 1825937507301907989366201266265438856226582534818128722273645368284603165417698622700056553255519915712421405765536229216344590152499365753395582053556158464 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G027082P02LogY) * q11EdgeS001G027082P02LogP6) / ((1 : Rat) - (q11EdgeS001G027082P02LogY ^ 2)))) = N3.frac (19869866714288972676958369575402380538243631348644478209339382022883596692228412880954730264462527533703507532219747566968352608805715886029) (912968753650953994683100633132719428113291267409064361136822684142301582708849311350028276627759957856210702882768114608172295076249682876697791026778079232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G027082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G027082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G027082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G027082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((995692885959 : Int) * 549755813888 - (497846442979 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G027082P02LogUp - q11EdgeS001G027082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (995692885958 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (497846442979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (995692885958 : Int) = (1 : Int) * 1099511627776 * (497846442979 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G027082P02LogUp - q11EdgeS001G027082P02LogDown) / q11EdgeS001G027082P02LogDown) = N3.frac (1) (995692885958) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (58375245944597526987826583831935666660169636536649515424410724898538285738688699433645471779090040722882395908453912903533866214329905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (912968753650953994683100633132719428113291267409064361136822684142301582708849311350028276627759957856210702882768114608172295076249682876697791026778079232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (31953906377783389813908522159645179983965194359317252639788793944980555394809725897250989681971598524967374600896884011286030327668738900684422685937232773120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5789804164621111681267502380409938411001447510087465978154070697695963875580430892633254243930946457449400324846454019146187816111464 : Int) * 912968753650953994683100633132719428113291267409064361136822684142301582708849311350028276627759957856210702882768114608172295076249682876697791026778079232 - (19869866714288972676958369575402380538243631348644478209339382022883596692228412880954730264462527533703507532219747566968352608805715886029 : Int) * 58375245944597526987826583831935666660169636536649515424410724898538285738688699433645471779090040722882395908453912903533866214329905) * (31953906377783389813908522159645179983965194359317252639788793944980555394809725897250989681971598524967374600896884011286030327668738900684422685937232773120 : Int) = (-3169269049377346615742048786693773140670703239745435760308522965574541885296137439308997302212001338072763585864641398287562102613631964821365923028877457671 : Int) * 58375245944597526987826583831935666660169636536649515424410724898538285738688699433645471779090040722882395908453912903533866214329905 * 912968753650953994683100633132719428113291267409064361136822684142301582708849311350028276627759957856210702882768114608172295076249682876697791026778079232 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082P02LogY) * q11EdgeS001G027082P02LogP6) / ((1 : Rat) - (q11EdgeS001G027082P02LogY ^ 2))))) = N3.frac (-3169269049377346615742048786693773140670703239745435760308522965574541885296137439308997302212001338072763585864641398287562102613631964821365923028877457671) (31953906377783389813908522159645179983965194359317252639788793944980555394809725897250989681971598524967374600896884011286030327668738900684422685937232773120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G027082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (31953906377783389813908522159645179983965194359317252639788793944980555394809725897250989681971598524967374600896884011286030327668738900684422685937232773120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3047361982134188634291507926907079695126075206691479934672240633485847033959362592434977501103553631302583179559410477760890038267969026630823391526912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3169269049377346615742048786693773140670703239745435760308522965574541885296137439308997302212001338072763585864641398287562102613631964821365923028877457671 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 31953906377783389813908522159645179983965194359317252639788793944980555394809725897250989681971598524967374600896884011286030327668738900684422685937232773120) * (3047361982134188634291507926907079695126075206691479934672240633485847033959362592434977501103553631302583179559410477760890038267969026630823391526912000000000000000000000 : Int) = (3922295682706515881780655369478380818740518464182660744962566173940653315572638051451346428401732073939890797872912844618906335281746431860188025129872001420087017323576233 : Int) * 31953906377783389813908522159645179983965194359317252639788793944980555394809725897250989681971598524967374600896884011286030327668738900684422685937232773120 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082P02LogY) * q11EdgeS001G027082P02LogP6) / ((1 : Rat) - (q11EdgeS001G027082P02LogY ^ 2))))) + ((q11EdgeS001G027082P02LogK : Rat) * L2.lo)) = N3.frac (3922295682706515881780655369478380818740518464182660744962566173940653315572638051451346428401732073939890797872912844618906335281746431860188025129872001420087017323576233) (3047361982134188634291507926907079695126075206691479934672240633485847033959362592434977501103553631302583179559410477760890038267969026630823391526912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (58375245944597526987826583831935666660169636536649515424410724898538285738688699433645471779090040722882395908453912903533866214329905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (912968753650953994683100633132719428113291267409064361136822684142301582708849311350028276627759957856210702882768114608172295076249682876697791026778079232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (10651302125927796604636174053215059994655064786439084213262931314993518464936575299083663227323866174989124866965628003762010109222912966894807561979077591040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5789804164621111681267502380409938411001447510087465978154070697695963875580430892633254243930946457449400324846454019146187816111464 : Int) * 912968753650953994683100633132719428113291267409064361136822684142301582708849311350028276627759957856210702882768114608172295076249682876697791026778079232 + (19869866714288972676958369575402380538243631348644478209339382022883596692228412880954730264462527533703507532219747566968352608805715886029 : Int) * 58375245944597526987826583831935666660169636536649515424410724898538285738688699433645471779090040722882395908453912903533866214329905) * (10651302125927796604636174053215059994655064786439084213262931314993518464936575299083663227323866174989124866965628003762010109222912966894807561979077591040 : Int) = (-1056423016459115074950459595488561917861610987192932694418109520153689077179798612485742948741033223747215024495904679680678282410434092345561102209588478547 : Int) * 58375245944597526987826583831935666660169636536649515424410724898538285738688699433645471779090040722882395908453912903533866214329905 * 912968753650953994683100633132719428113291267409064361136822684142301582708849311350028276627759957856210702882768114608172295076249682876697791026778079232 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P02LogY) * q11EdgeS001G027082P02LogP6) / ((1 : Rat) - (q11EdgeS001G027082P02LogY ^ 2))))) = N3.frac (-1056423016459115074950459595488561917861610987192932694418109520153689077179798612485742948741033223747215024495904679680678282410434092345561102209588478547) (10651302125927796604636174053215059994655064786439084213262931314993518464936575299083663227323866174989124866965628003762010109222912966894807561979077591040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (10651302125927796604636174053215059994655064786439084213262931314993518464936575299083663227323866174989124866965628003762010109222912966894807561979077591040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (995692885958 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (10651302125927796604636174053215059994655064786439084213262931314993518464936575299083663227323866174989124866965628003762010109222912966894807561979077591040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1056423016459115074950459595488561917861610987192932694418109520153689077179798612485742948741033223747215024495904679680678282410434092345561102209588478547 : Int) * 995692885958 + (1 : Int) * 10651302125927796604636174053215059994655064786439084213262931314993518464936575299083663227323866174989124866965628003762010109222912966894807561979077591040) * (10651302125927796604636174053215059994655064786439084213262931314993518464936575299083663227323866174989124866965628003762010109222912966894807561979077591040 : Int) = (-1056423016448417698002064800553300368307368169115860219335992554856106501243334618653142578992029233417628564270023587871358441734427250394884354752317571667 : Int) * 10651302125927796604636174053215059994655064786439084213262931314993518464936575299083663227323866174989124866965628003762010109222912966894807561979077591040 * 995692885958 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P02LogY) * q11EdgeS001G027082P02LogP6) / ((1 : Rat) - (q11EdgeS001G027082P02LogY ^ 2))))) + ((q11EdgeS001G027082P02LogUp - q11EdgeS001G027082P02LogDown) / q11EdgeS001G027082P02LogDown)) = N3.frac (-1056423016448417698002064800553300368307368169115860219335992554856106501243334618653142578992029233417628564270023587871358441734427250394884354752317571667) (10651302125927796604636174053215059994655064786439084213262931314993518464936575299083663227323866174989124866965628003762010109222912966894807561979077591040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G027082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (10651302125927796604636174053215059994655064786439084213262931314993518464936575299083663227323866174989124866965628003762010109222912966894807561979077591040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1015787327378062878097169308969026565042025068897159978224080211161949011319787530811659167034517877100861059853136825920296679422656342210274463842304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1056423016448417698002064800553300368307368169115860219335992554856106501243334618653142578992029233417628564270023587871358441734427250394884354752317571667 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 10651302125927796604636174053215059994655064786439084213262931314993518464936575299083663227323866174989124866965628003762010109222912966894807561979077591040) * (1015787327378062878097169308969026565042025068897159978224080211161949011319787530811659167034517877100861059853136825920296679422656342210274463842304000000000000000000000 : Int) = (1307431894236525519509000366365148711817836591965520292770613148173802750814585887451998424565101598143588040832595457118815257417553884093016627814390464085962311049866269 : Int) * 10651302125927796604636174053215059994655064786439084213262931314993518464936575299083663227323866174989124866965628003762010109222912966894807561979077591040 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P02LogY) * q11EdgeS001G027082P02LogP6) / ((1 : Rat) - (q11EdgeS001G027082P02LogY ^ 2))))) + ((q11EdgeS001G027082P02LogUp - q11EdgeS001G027082P02LogDown) / q11EdgeS001G027082P02LogDown)) + ((q11EdgeS001G027082P02LogK : Rat) * L2.hi)) = N3.frac (1307431894236525519509000366365148711817836591965520292770613148173802750814585887451998424565101598143588040832595457118815257417553884093016627814390464085962311049866269) (1015787327378062878097169308969026565042025068897159978224080211161949011319787530811659167034517877100861059853136825920296679422656342210274463842304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3047361982134188634291507926907079695126075206691479934672240633485847033959362592434977501103553631302583179559410477760890038267969026630823391526912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1415194432428 : Int) * 3047361982134188634291507926907079695126075206691479934672240633485847033959362592434977501103553631302583179559410477760890038267969026630823391526912000000000000000000000 ≤ (3922295682706515881780655369478380818740518464182660744962566173940653315572638051451346428401732073939890797872912844618906335281746431860188025129872001420087017323576233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2360330017785348163721643415293782682669135236735824582561615031215287900074079589678945770360143622090277984413173087754212059583476497734105956424524001010014847456247808 rfl
  have hInt115 : (3922295682706515881780655369478380818740518464182660744962566173940653315572638051451346428401732073939890797872912844618906335281746431860188025129872001420087017323576233 : Int) * 1099511627776 < ((1415194432428 : Int)+1) * 3047361982134188634291507926907079695126075206691479934672240633485847033959362592434977501103553631302583179559410477760890038267969026630823391526912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 687031964348840470569864511613297012456939969955655352110625602270559133885283002756031730743410009212305195146237390006677978684492528896717435102387998989985152543752191 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082P02LogY) * q11EdgeS001G027082P02LogP6) / ((1 : Rat) - (q11EdgeS001G027082P02LogY ^ 2))))) + ((q11EdgeS001G027082P02LogK : Rat) * L2.lo))) = N3.frac (1415194432428) 1099511627776 := root129_rdn_cert (1415194432428 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1015787327378062878097169308969026565042025068897159978224080211161949011319787530811659167034517877100861059853136825920296679422656342210274463842304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1415194432430 : Int)-1) * 1015787327378062878097169308969026565042025068897159978224080211161949011319787530811659167034517877100861059853136825920296679422656342210274463842304000000000000000000000 < (1307431894236525519509000366365148711817836591965520292770613148173802750814585887451998424565101598143588040832595457118815257417553884093016627814390464085962311049866269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 892739235707301386785331671866919312079604018135753710260842631947428191826976270552968922268462966966416922058535892959623597517380612813124524732072613825292935305887743 rfl
  have hInt119 : (1307431894236525519509000366365148711817836591965520292770613148173802750814585887451998424565101598143588040832595457118815257417553884093016627814390464085962311049866269 : Int) * 1099511627776 ≤ (1415194432430 : Int) * 1015787327378062878097169308969026565042025068897159978224080211161949011319787530811659167034517877100861059853136825920296679422656342210274463842304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123048091670761491311837637102107252962421050761406267963237579214520819492811260258690244766054910134444137794600932960673081905275729397149939110231386174707064694112256 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P02LogY) * q11EdgeS001G027082P02LogP6) / ((1 : Rat) - (q11EdgeS001G027082P02LogY ^ 2))))) + ((q11EdgeS001G027082P02LogUp - q11EdgeS001G027082P02LogDown) / q11EdgeS001G027082P02LogDown)) + ((q11EdgeS001G027082P02LogK : Rat) * L2.hi))) = N3.frac (1415194432430) 1099511627776 := root129_rup_cert (1415194432430 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G027082P02LogPositive.lo = N3.frac (353798608107) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G027082P02LogPositive.hi = N3.frac (707597216215) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1415194432428 : Int) * 274877906944 = (353798608107 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082P02LogY) * q11EdgeS001G027082P02LogP6) / ((1 : Rat) - (q11EdgeS001G027082P02LogY ^ 2))))) + ((q11EdgeS001G027082P02LogK : Rat) * L2.lo))) = q11EdgeS001G027082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1415194432430 : Int) * 549755813888 = (707597216215 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G027082P02LogY * q11EdgeS001G027082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P02LogY) * q11EdgeS001G027082P02LogP6) / ((1 : Rat) - (q11EdgeS001G027082P02LogY ^ 2))))) + ((q11EdgeS001G027082P02LogUp - q11EdgeS001G027082P02LogDown) / q11EdgeS001G027082P02LogDown)) + ((q11EdgeS001G027082P02LogK : Rat) * L2.hi))) = q11EdgeS001G027082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G027082P02LogValue : QI := ⟨((353798608107 : Rat) / 274877906944), ((707597216215 : Rat) / 549755813888)⟩
theorem q11EdgeS001G027082P02LogValue_exact : logI q11EdgeS001G027082P02LogArgument = q11EdgeS001G027082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G027082P02LogArgument q11EdgeS001G027082P02LogK q11EdgeS001G027082P02LogPositive q11EdgeS001G027082P02LogValue q11EdgeS001G027082P02LogK_exact q11EdgeS001G027082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P02LogArgument = N3.frac (355643399926407071090986420312576151684441) (98181391841682553141533422393886025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98181391841682553141533422393886025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98181391841682553141533422393886024999999 rfl
  have hInt7 : (0 : Int) * 98181391841682553141533422393886025000000 < (355643399926407071090986420312576151684441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 355643399926407071090986420312576151684440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G027082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082P02LogPositive.lo = N3.frac (353798608107) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G027082P02LogPositive.hi = N3.frac (707597216215) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G027082P02LogValue.lo = N3.frac (353798608107) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G027082P02LogValue.hi = N3.frac (707597216215) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (353798608107 : Int) * 274877906944 = (353798608107 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G027082P02LogPositive.lo = q11EdgeS001G027082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (707597216215 : Int) * 549755813888 = (707597216215 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G027082P02LogPositive.hi = q11EdgeS001G027082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G027082P02AtanMagnitude : Rat := ((595204416917636104229 : Rat) / 37082367887500000000)
def q11EdgeS001G027082P02AtanReduced : Rat := ((37082367887500000000 : Rat) / 595204416917636104229)
def q11EdgeS001G027082P02AtanRatio : Rat := ((37082367887500000000 : Rat) / 595204416917636104229)
def q11EdgeS001G027082P02AtanDown : Rat := ((34250833427 : Rat) / 549755813888)
def q11EdgeS001G027082P02AtanUp : Rat := ((68501666855 : Rat) / 1099511627776)
def q11EdgeS001G027082P02AtanIndex : Nat := 0
theorem q11EdgeS001G027082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G027082P02AtanArgument = q11EdgeS001G027082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G027082P02AtanArgument = N3.frac (595204416917636104229) (37082367887500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt5 : (0 : Int) * 37082367887500000000 ≤ (595204416917636104229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595204416917636104229 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G027082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G027082P02AtanMagnitude = N3.frac (595204416917636104229) (37082367887500000000) := rfl
  have hInt8 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (595204416917636104229 : Int) * 37082367887500000000 = (595204416917636104229 : Int) * 37082367887500000000 := rfl
  have hBridge11 : q11EdgeS001G027082P02AtanArgument = q11EdgeS001G027082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G027082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G027082P02AtanMagnitude = q11EdgeS001G027082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G027082P02AtanMagnitude = N3.frac (595204416917636104229) (37082367887500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt5 : (1 : Int) * 37082367887500000000 < (595204416917636104229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 558122049030136104228 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G027082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (595204416917636104229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (595204416917636104229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 37082367887500000000 * (595204416917636104229 : Int) = (37082367887500000000 : Int) * 1 * (595204416917636104229 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G027082P02AtanMagnitude) = N3.frac (37082367887500000000) (595204416917636104229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G027082P02AtanReduced = N3.frac (37082367887500000000) (595204416917636104229) := rfl
  have hInt14 : (595204416917636104229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (595204416917636104229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (37082367887500000000 : Int) * 595204416917636104229 = (37082367887500000000 : Int) * 595204416917636104229 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G027082P02AtanMagnitude) = q11EdgeS001G027082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G027082P02AtanIndex_exact : atIdx q11EdgeS001G027082P02AtanReduced = q11EdgeS001G027082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G027082P02AtanReduced = N3.frac (37082367887500000000) (595204416917636104229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (595204416917636104229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595204416917636104228 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (37082367887500000000 : Int) * 8 < (1 : Int) * 595204416917636104229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298545473817636104228 rfl
  have hBridge13 : q11EdgeS001G027082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G027082P02AtanIndex]
theorem q11EdgeS001G027082P02AtanRatio_exact : (q11EdgeS001G027082P02AtanReduced - (q11EdgeS001G027082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G027082P02AtanReduced * ((q11EdgeS001G027082P02AtanIndex : Rat) / 4)) = q11EdgeS001G027082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G027082P02AtanReduced = N3.frac (37082367887500000000) (595204416917636104229) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G027082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G027082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G027082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G027082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (595204416917636104229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (595204416917636104229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((37082367887500000000 : Int) * 1 - (0 : Int) * 595204416917636104229) * (595204416917636104229 : Int) = (37082367887500000000 : Int) * 595204416917636104229 * 1 := rfl
  have hBridge16 : (q11EdgeS001G027082P02AtanReduced - ((q11EdgeS001G027082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (37082367887500000000) (595204416917636104229) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (595204416917636104229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37082367887500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 595204416917636104229 * 1 := rfl
  have hBridge22 : (q11EdgeS001G027082P02AtanReduced * ((q11EdgeS001G027082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G027082P02AtanReduced * ((q11EdgeS001G027082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (595204416917636104229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (595204416917636104229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (37082367887500000000 : Int) * 1 * (595204416917636104229 : Int) = (37082367887500000000 : Int) * 595204416917636104229 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082P02AtanReduced - ((q11EdgeS001G027082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082P02AtanReduced * ((q11EdgeS001G027082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (37082367887500000000) (595204416917636104229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G027082P02AtanRatio = N3.frac (37082367887500000000) (595204416917636104229) := rfl
  have hInt35 : (595204416917636104229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (595204416917636104229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (37082367887500000000 : Int) * 595204416917636104229 = (37082367887500000000 : Int) * 595204416917636104229 := rfl
  have hBridge38 : ((q11EdgeS001G027082P02AtanReduced - ((q11EdgeS001G027082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082P02AtanReduced * ((q11EdgeS001G027082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G027082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G027082P02AtanDown_exact : rdn q11EdgeS001G027082P02AtanRatio = q11EdgeS001G027082P02AtanDown := by
  have hBridge1 : q11EdgeS001G027082P02AtanRatio = N3.frac (37082367887500000000) (595204416917636104229) := rfl
  have hInt2 : 0 < (595204416917636104229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (68501666854 : Int) * 595204416917636104229 ≤ (37082367887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52365474102621474434 rfl
  have hInt4 : (37082367887500000000 : Int) * 1099511627776 < ((68501666854 : Int)+1) * 595204416917636104229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542838942815014629794 rfl
  have hBridge5 : (rdn q11EdgeS001G027082P02AtanRatio) = N3.frac (68501666854) 1099511627776 := root129_rdn_cert (68501666854 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082P02AtanDown = N3.frac (34250833427) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68501666854 : Int) * 549755813888 = (34250833427 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G027082P02AtanRatio) = q11EdgeS001G027082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G027082P02AtanUp_exact : rup q11EdgeS001G027082P02AtanRatio = q11EdgeS001G027082P02AtanUp := by
  have hBridge1 : q11EdgeS001G027082P02AtanRatio = N3.frac (37082367887500000000) (595204416917636104229) := rfl
  have hInt2 : 0 < (595204416917636104229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((68501666855 : Int)-1) * 595204416917636104229 < (37082367887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52365474102621474433 rfl
  have hInt4 : (37082367887500000000 : Int) * 1099511627776 ≤ (68501666855 : Int) * 595204416917636104229 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 542838942815014629795 rfl
  have hBridge5 : (rup q11EdgeS001G027082P02AtanRatio) = N3.frac (68501666855) 1099511627776 := root129_rup_cert (68501666855 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082P02AtanUp = N3.frac (68501666855) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68501666855 : Int) * 1099511627776 = (68501666855 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G027082P02AtanRatio) = q11EdgeS001G027082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G027082P02AtanH0 : Rat := ((8726509828944368487188134957904600453979264401707664602093854170649606637766265431365894238792505985781051247141964443757 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G027082P02AtanH1 : Rat := ((9614591095355740837662519936464062589034657148752057702198589789365172506812322065476426034794907 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G027082P02AtanH2 : Rat := ((19078757654264226464916019918950040170171676865029869906394062420875470237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G027082P02AtanH3 : Rat := ((9015827451862206743440172335427308780639456763695 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G027082P02AtanH4 : Rat := ((3313987927626233325363023 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G027082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082P02AtanP1 : Rat := ((1173119590444100564329 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G027082P02AtanP2 : Rat := ((1376209573483734244086035521457336267220241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G027082P02AtanP3 : Rat := ((1614458411210488636310268687958337130201082386390817372231383289 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G027082P02AtanP4 : Rat := ((1893952790148281724232240259396754355923186313041752292519741773676065682609200098081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G027082P02AtanP5 : Rat := ((2221833121499213798453154783206229170805334353625628067679970582087785773458471115775958871515054249952649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G027082P02AtanP6 : Rat := ((2606475961528295219666372043904300156793465833480962530097891212524621331842738798376900175770252750103138709916931242428457521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G027082P02AtanH6_exact : hsum (-q11EdgeS001G027082P02AtanDown ^ 2) 6 0 = q11EdgeS001G027082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G027082P02AtanDown = N3.frac (34250833427) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34250833427 : Int) * (34250833427 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1173119590444100564329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanDown) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P02AtanDown ^ 2) = (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanDown) := pow_two q11EdgeS001G027082P02AtanDown
  have hBridge8 : (q11EdgeS001G027082P02AtanDown ^ 2) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P02AtanDown ^ 2)) = N3.frac (-1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G027082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G027082P02AtanH5_exact : hsum (-q11EdgeS001G027082P02AtanDown ^ 2) 5 1 = q11EdgeS001G027082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G027082P02AtanDown = N3.frac (34250833427) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34250833427 : Int) * (34250833427 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1173119590444100564329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanDown) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P02AtanDown ^ 2) = (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanDown) := pow_two q11EdgeS001G027082P02AtanDown
  have hBridge8 : (q11EdgeS001G027082P02AtanDown ^ 2) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P02AtanDown ^ 2)) = N3.frac (-1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1173119590444100564329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P02AtanDown ^ 2)) * q11EdgeS001G027082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082P02AtanDown ^ 2)) * q11EdgeS001G027082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082P02AtanDown ^ 2)) * q11EdgeS001G027082P02AtanH6)) = q11EdgeS001G027082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P02AtanDown ^ 2) 5 0 q11EdgeS001G027082P02AtanH6 q11EdgeS001G027082P02AtanH5 q11EdgeS001G027082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4768d22017a95b17 : q11EdgeS001G027082P02AtanH4 = N3.frac (3313987927626233325363023) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G027082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P02AtanH4_exact : hsum (-q11EdgeS001G027082P02AtanDown ^ 2) 4 2 = q11EdgeS001G027082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G027082P02AtanDown = N3.frac (34250833427) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34250833427 : Int) * (34250833427 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1173119590444100564329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanDown) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P02AtanDown ^ 2) = (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanDown) := pow_two q11EdgeS001G027082P02AtanDown
  have hBridge8 : (q11EdgeS001G027082P02AtanDown ^ 2) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P02AtanDown ^ 2)) = N3.frac (-1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P02AtanH4 = N3.frac (3313987927626233325363023) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4768d22017a95b17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1173119590444100564329 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1173119590444100564329 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P02AtanDown ^ 2)) * q11EdgeS001G027082P02AtanH5) = N3.frac (-1173119590444100564329) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1173119590444100564329 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3313987927626233325363023 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082P02AtanDown ^ 2)) * q11EdgeS001G027082P02AtanH5)) = N3.frac (3313987927626233325363023) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3313987927626233325363023 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3313987927626233325363023 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082P02AtanDown ^ 2)) * q11EdgeS001G027082P02AtanH5)) = q11EdgeS001G027082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P02AtanDown ^ 2) 4 1 q11EdgeS001G027082P02AtanH5 q11EdgeS001G027082P02AtanH4 q11EdgeS001G027082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fe6e02a7a3713b5f : q11EdgeS001G027082P02AtanH3 = N3.frac (9015827451862206743440172335427308780639456763695) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G027082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P02AtanH3_exact : hsum (-q11EdgeS001G027082P02AtanDown ^ 2) 3 3 = q11EdgeS001G027082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G027082P02AtanDown = N3.frac (34250833427) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34250833427 : Int) * (34250833427 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1173119590444100564329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanDown) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P02AtanDown ^ 2) = (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanDown) := pow_two q11EdgeS001G027082P02AtanDown
  have hBridge8 : (q11EdgeS001G027082P02AtanDown ^ 2) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P02AtanDown ^ 2)) = N3.frac (-1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P02AtanH3 = N3.frac (9015827451862206743440172335427308780639456763695) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fe6e02a7a3713b5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P02AtanH4 = N3.frac (3313987927626233325363023) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4768d22017a95b17
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1173119590444100564329 : Int) * (3313987927626233325363023 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3887704160393580420732509572098914783089406567 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P02AtanDown ^ 2)) * q11EdgeS001G027082P02AtanH4) = N3.frac (-3887704160393580420732509572098914783089406567) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3887704160393580420732509572098914783089406567 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9015827451862206743440172335427308780639456763695 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082P02AtanDown ^ 2)) * q11EdgeS001G027082P02AtanH4)) = N3.frac (9015827451862206743440172335427308780639456763695) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9015827451862206743440172335427308780639456763695 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9015827451862206743440172335427308780639456763695 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082P02AtanDown ^ 2)) * q11EdgeS001G027082P02AtanH4)) = q11EdgeS001G027082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P02AtanDown ^ 2) 3 2 q11EdgeS001G027082P02AtanH4 q11EdgeS001G027082P02AtanH3 q11EdgeS001G027082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8f50de0885bd3c78 : q11EdgeS001G027082P02AtanH2 = N3.frac (19078757654264226464916019918950040170171676865029869906394062420875470237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G027082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P02AtanH2_exact : hsum (-q11EdgeS001G027082P02AtanDown ^ 2) 2 4 = q11EdgeS001G027082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G027082P02AtanDown = N3.frac (34250833427) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34250833427 : Int) * (34250833427 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1173119590444100564329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanDown) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P02AtanDown ^ 2) = (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanDown) := pow_two q11EdgeS001G027082P02AtanDown
  have hBridge8 : (q11EdgeS001G027082P02AtanDown ^ 2) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P02AtanDown ^ 2)) = N3.frac (-1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P02AtanH2 = N3.frac (19078757654264226464916019918950040170171676865029869906394062420875470237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8f50de0885bd3c78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P02AtanH3 = N3.frac (9015827451862206743440172335427308780639456763695) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fe6e02a7a3713b5f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1173119590444100564329 : Int) * (9015827451862206743440172335427308780639456763695 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-10576643807843270770624666256374876804559441165288324903290945499235655 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P02AtanDown ^ 2)) * q11EdgeS001G027082P02AtanH3) = N3.frac (-10576643807843270770624666256374876804559441165288324903290945499235655) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-10576643807843270770624666256374876804559441165288324903290945499235655 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19078757654264226464916019918950040170171676865029869906394062420875470237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082P02AtanDown ^ 2)) * q11EdgeS001G027082P02AtanH3)) = N3.frac (19078757654264226464916019918950040170171676865029869906394062420875470237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19078757654264226464916019918950040170171676865029869906394062420875470237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19078757654264226464916019918950040170171676865029869906394062420875470237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082P02AtanDown ^ 2)) * q11EdgeS001G027082P02AtanH3)) = q11EdgeS001G027082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P02AtanDown ^ 2) 2 3 q11EdgeS001G027082P02AtanH3 q11EdgeS001G027082P02AtanH2 q11EdgeS001G027082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1b1d96bb7dccc769 : q11EdgeS001G027082P02AtanH1 = N3.frac (9614591095355740837662519936464062589034657148752057702198589789365172506812322065476426034794907) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G027082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P02AtanH1_exact : hsum (-q11EdgeS001G027082P02AtanDown ^ 2) 1 5 = q11EdgeS001G027082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G027082P02AtanDown = N3.frac (34250833427) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34250833427 : Int) * (34250833427 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1173119590444100564329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanDown) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P02AtanDown ^ 2) = (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanDown) := pow_two q11EdgeS001G027082P02AtanDown
  have hBridge8 : (q11EdgeS001G027082P02AtanDown ^ 2) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P02AtanDown ^ 2)) = N3.frac (-1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P02AtanH1 = N3.frac (9614591095355740837662519936464062589034657148752057702198589789365172506812322065476426034794907) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1b1d96bb7dccc769
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P02AtanH2 = N3.frac (19078757654264226464916019918950040170171676865029869906394062420875470237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8f50de0885bd3c78
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1173119590444100564329 : Int) * (19078757654264226464916019918950040170171676865029869906394062420875470237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-22381664365552698143144401918096365520513645474246787210914339676482896612052291072484943375973 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P02AtanDown ^ 2)) * q11EdgeS001G027082P02AtanH2) = N3.frac (-22381664365552698143144401918096365520513645474246787210914339676482896612052291072484943375973) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-22381664365552698143144401918096365520513645474246787210914339676482896612052291072484943375973 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9614591095355740837662519936464062589034657148752057702198589789365172506812322065476426034794907 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082P02AtanDown ^ 2)) * q11EdgeS001G027082P02AtanH2)) = N3.frac (9614591095355740837662519936464062589034657148752057702198589789365172506812322065476426034794907) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9614591095355740837662519936464062589034657148752057702198589789365172506812322065476426034794907 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9614591095355740837662519936464062589034657148752057702198589789365172506812322065476426034794907 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082P02AtanDown ^ 2)) * q11EdgeS001G027082P02AtanH2)) = q11EdgeS001G027082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P02AtanDown ^ 2) 1 4 q11EdgeS001G027082P02AtanH2 q11EdgeS001G027082P02AtanH1 q11EdgeS001G027082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_df4341c3f9d83cf0 : q11EdgeS001G027082P02AtanH0 = N3.frac (8726509828944368487188134957904600453979264401707664602093854170649606637766265431365894238792505985781051247141964443757) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G027082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P02AtanH0_exact : hsum (-q11EdgeS001G027082P02AtanDown ^ 2) 0 6 = q11EdgeS001G027082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G027082P02AtanDown = N3.frac (34250833427) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34250833427 : Int) * (34250833427 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1173119590444100564329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanDown) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P02AtanDown ^ 2) = (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanDown) := pow_two q11EdgeS001G027082P02AtanDown
  have hBridge8 : (q11EdgeS001G027082P02AtanDown ^ 2) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P02AtanDown ^ 2)) = N3.frac (-1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P02AtanH0 = N3.frac (8726509828944368487188134957904600453979264401707664602093854170649606637766265431365894238792505985781051247141964443757) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_df4341c3f9d83cf0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P02AtanH1 = N3.frac (9614591095355740837662519936464062589034657148752057702198589789365172506812322065476426034794907) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1b1d96bb7dccc769
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1173119590444100564329 : Int) * (9614591095355740837662519936464062589034657148752057702198589789365172506812322065476426034794907 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-11279065168071222926864974703247343435218578910752850990359374675924622280955993821333445890772906724226575988475072403 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P02AtanDown ^ 2)) * q11EdgeS001G027082P02AtanH1) = N3.frac (-11279065168071222926864974703247343435218578910752850990359374675924622280955993821333445890772906724226575988475072403) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-11279065168071222926864974703247343435218578910752850990359374675924622280955993821333445890772906724226575988475072403 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8726509828944368487188134957904600453979264401707664602093854170649606637766265431365894238792505985781051247141964443757 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082P02AtanDown ^ 2)) * q11EdgeS001G027082P02AtanH1)) = N3.frac (8726509828944368487188134957904600453979264401707664602093854170649606637766265431365894238792505985781051247141964443757) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8726509828944368487188134957904600453979264401707664602093854170649606637766265431365894238792505985781051247141964443757 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8726509828944368487188134957904600453979264401707664602093854170649606637766265431365894238792505985781051247141964443757 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082P02AtanDown ^ 2)) * q11EdgeS001G027082P02AtanH1)) = q11EdgeS001G027082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P02AtanDown ^ 2) 0 5 q11EdgeS001G027082P02AtanH1 q11EdgeS001G027082P02AtanH0 q11EdgeS001G027082P02AtanH1_exact hBridge33
theorem q11EdgeS001G027082P02AtanP0_exact : (q11EdgeS001G027082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G027082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G027082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a79830a77dcbcdf5 : q11EdgeS001G027082P02AtanP1 = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G027082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P02AtanP1_exact : (q11EdgeS001G027082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G027082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G027082P02AtanP1 = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a79830a77dcbcdf5
  have hBridge2 : q11EdgeS001G027082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082P02AtanDown = N3.frac (34250833427) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34250833427 : Int) * (34250833427 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1173119590444100564329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanDown) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P02AtanDown ^ 2) = (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanDown) := pow_two q11EdgeS001G027082P02AtanDown
  have hBridge10 : (q11EdgeS001G027082P02AtanDown ^ 2) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1173119590444100564329 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1173119590444100564329 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P02AtanP0 * (q11EdgeS001G027082P02AtanDown ^ 2)) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1173119590444100564329 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1173119590444100564329 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P02AtanP0 * (q11EdgeS001G027082P02AtanDown ^ 2)) = q11EdgeS001G027082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P02AtanDown ^ 2) 0 q11EdgeS001G027082P02AtanP0 q11EdgeS001G027082P02AtanP1 q11EdgeS001G027082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_68572f6bb02b4347 : q11EdgeS001G027082P02AtanP2 = N3.frac (1376209573483734244086035521457336267220241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G027082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P02AtanP2_exact : (q11EdgeS001G027082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G027082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G027082P02AtanP2 = N3.frac (1376209573483734244086035521457336267220241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_68572f6bb02b4347
  have hBridge2 : q11EdgeS001G027082P02AtanP1 = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a79830a77dcbcdf5
  have hBridge3 : q11EdgeS001G027082P02AtanDown = N3.frac (34250833427) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34250833427 : Int) * (34250833427 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1173119590444100564329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanDown) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P02AtanDown ^ 2) = (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanDown) := pow_two q11EdgeS001G027082P02AtanDown
  have hBridge10 : (q11EdgeS001G027082P02AtanDown ^ 2) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1173119590444100564329 : Int) * (1173119590444100564329 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1376209573483734244086035521457336267220241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P02AtanP1 * (q11EdgeS001G027082P02AtanDown ^ 2)) = N3.frac (1376209573483734244086035521457336267220241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1376209573483734244086035521457336267220241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1376209573483734244086035521457336267220241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P02AtanP1 * (q11EdgeS001G027082P02AtanDown ^ 2)) = q11EdgeS001G027082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P02AtanDown ^ 2) 1 q11EdgeS001G027082P02AtanP1 q11EdgeS001G027082P02AtanP2 q11EdgeS001G027082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_201e044a7ad3a784 : q11EdgeS001G027082P02AtanP3 = N3.frac (1614458411210488636310268687958337130201082386390817372231383289) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G027082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P02AtanP3_exact : (q11EdgeS001G027082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G027082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G027082P02AtanP3 = N3.frac (1614458411210488636310268687958337130201082386390817372231383289) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_201e044a7ad3a784
  have hBridge2 : q11EdgeS001G027082P02AtanP2 = N3.frac (1376209573483734244086035521457336267220241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_68572f6bb02b4347
  have hBridge3 : q11EdgeS001G027082P02AtanDown = N3.frac (34250833427) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34250833427 : Int) * (34250833427 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1173119590444100564329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanDown) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P02AtanDown ^ 2) = (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanDown) := pow_two q11EdgeS001G027082P02AtanDown
  have hBridge10 : (q11EdgeS001G027082P02AtanDown ^ 2) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1376209573483734244086035521457336267220241 : Int) * (1173119590444100564329 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1614458411210488636310268687958337130201082386390817372231383289 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P02AtanP2 * (q11EdgeS001G027082P02AtanDown ^ 2)) = N3.frac (1614458411210488636310268687958337130201082386390817372231383289) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1614458411210488636310268687958337130201082386390817372231383289 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1614458411210488636310268687958337130201082386390817372231383289 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P02AtanP2 * (q11EdgeS001G027082P02AtanDown ^ 2)) = q11EdgeS001G027082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P02AtanDown ^ 2) 2 q11EdgeS001G027082P02AtanP2 q11EdgeS001G027082P02AtanP3 q11EdgeS001G027082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ddeeb2752af5cde9 : q11EdgeS001G027082P02AtanP4 = N3.frac (1893952790148281724232240259396754355923186313041752292519741773676065682609200098081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G027082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P02AtanP4_exact : (q11EdgeS001G027082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G027082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G027082P02AtanP4 = N3.frac (1893952790148281724232240259396754355923186313041752292519741773676065682609200098081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ddeeb2752af5cde9
  have hBridge2 : q11EdgeS001G027082P02AtanP3 = N3.frac (1614458411210488636310268687958337130201082386390817372231383289) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_201e044a7ad3a784
  have hBridge3 : q11EdgeS001G027082P02AtanDown = N3.frac (34250833427) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34250833427 : Int) * (34250833427 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1173119590444100564329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanDown) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P02AtanDown ^ 2) = (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanDown) := pow_two q11EdgeS001G027082P02AtanDown
  have hBridge10 : (q11EdgeS001G027082P02AtanDown ^ 2) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1614458411210488636310268687958337130201082386390817372231383289 : Int) * (1173119590444100564329 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1893952790148281724232240259396754355923186313041752292519741773676065682609200098081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P02AtanP3 * (q11EdgeS001G027082P02AtanDown ^ 2)) = N3.frac (1893952790148281724232240259396754355923186313041752292519741773676065682609200098081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1893952790148281724232240259396754355923186313041752292519741773676065682609200098081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1893952790148281724232240259396754355923186313041752292519741773676065682609200098081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P02AtanP3 * (q11EdgeS001G027082P02AtanDown ^ 2)) = q11EdgeS001G027082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P02AtanDown ^ 2) 3 q11EdgeS001G027082P02AtanP3 q11EdgeS001G027082P02AtanP4 q11EdgeS001G027082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_86ebfce289c4216d : q11EdgeS001G027082P02AtanP5 = N3.frac (2221833121499213798453154783206229170805334353625628067679970582087785773458471115775958871515054249952649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G027082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P02AtanP5_exact : (q11EdgeS001G027082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G027082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G027082P02AtanP5 = N3.frac (2221833121499213798453154783206229170805334353625628067679970582087785773458471115775958871515054249952649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_86ebfce289c4216d
  have hBridge2 : q11EdgeS001G027082P02AtanP4 = N3.frac (1893952790148281724232240259396754355923186313041752292519741773676065682609200098081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ddeeb2752af5cde9
  have hBridge3 : q11EdgeS001G027082P02AtanDown = N3.frac (34250833427) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34250833427 : Int) * (34250833427 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1173119590444100564329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanDown) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P02AtanDown ^ 2) = (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanDown) := pow_two q11EdgeS001G027082P02AtanDown
  have hBridge10 : (q11EdgeS001G027082P02AtanDown ^ 2) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1893952790148281724232240259396754355923186313041752292519741773676065682609200098081 : Int) * (1173119590444100564329 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2221833121499213798453154783206229170805334353625628067679970582087785773458471115775958871515054249952649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P02AtanP4 * (q11EdgeS001G027082P02AtanDown ^ 2)) = N3.frac (2221833121499213798453154783206229170805334353625628067679970582087785773458471115775958871515054249952649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2221833121499213798453154783206229170805334353625628067679970582087785773458471115775958871515054249952649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2221833121499213798453154783206229170805334353625628067679970582087785773458471115775958871515054249952649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P02AtanP4 * (q11EdgeS001G027082P02AtanDown ^ 2)) = q11EdgeS001G027082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P02AtanDown ^ 2) 4 q11EdgeS001G027082P02AtanP4 q11EdgeS001G027082P02AtanP5 q11EdgeS001G027082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9242fee5edb35979 : q11EdgeS001G027082P02AtanP6 = N3.frac (2606475961528295219666372043904300156793465833480962530097891212524621331842738798376900175770252750103138709916931242428457521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G027082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P02AtanP6_exact : (q11EdgeS001G027082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G027082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G027082P02AtanP6 = N3.frac (2606475961528295219666372043904300156793465833480962530097891212524621331842738798376900175770252750103138709916931242428457521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9242fee5edb35979
  have hBridge2 : q11EdgeS001G027082P02AtanP5 = N3.frac (2221833121499213798453154783206229170805334353625628067679970582087785773458471115775958871515054249952649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_86ebfce289c4216d
  have hBridge3 : q11EdgeS001G027082P02AtanDown = N3.frac (34250833427) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34250833427 : Int) * (34250833427 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1173119590444100564329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanDown) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P02AtanDown ^ 2) = (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanDown) := pow_two q11EdgeS001G027082P02AtanDown
  have hBridge10 : (q11EdgeS001G027082P02AtanDown ^ 2) = N3.frac (1173119590444100564329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2221833121499213798453154783206229170805334353625628067679970582087785773458471115775958871515054249952649 : Int) * (1173119590444100564329 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2606475961528295219666372043904300156793465833480962530097891212524621331842738798376900175770252750103138709916931242428457521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P02AtanP5 * (q11EdgeS001G027082P02AtanDown ^ 2)) = N3.frac (2606475961528295219666372043904300156793465833480962530097891212524621331842738798376900175770252750103138709916931242428457521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2606475961528295219666372043904300156793465833480962530097891212524621331842738798376900175770252750103138709916931242428457521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2606475961528295219666372043904300156793465833480962530097891212524621331842738798376900175770252750103138709916931242428457521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P02AtanP5 * (q11EdgeS001G027082P02AtanDown ^ 2)) = q11EdgeS001G027082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P02AtanDown ^ 2) 5 q11EdgeS001G027082P02AtanP5 q11EdgeS001G027082P02AtanP6 q11EdgeS001G027082P02AtanP5_exact hBridge19
def q11EdgeS001G027082P02AtanSeries : QI := ⟨((1174342395780033516395763711107426250366375668601211184552004944680812371794266545149032073675508078694651842979303986334609239449236034320621113142588474053 : Rat) / (45045 * 2 ^ 507)), ((1174342395797199560290109499145553697955405480423201812562379736336933312089564315848098150469300259752918468479950339239945659964821128204702661489781112123 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G027082P02AtanShifted : QI := ⟨((1174342395780033516395763711107426250366375668601211184552004944680812371794266545149032073675508078694651842979303986334609239449236034320621113142588474053 : Rat) / (45045 * 2 ^ 507)), ((1174342395797199560290109499145553697955405480423201812562379736336933312089564315848098150469300259752918468479950339239945659964821128204702661489781112123 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G027082P02AtanPositive : QI := ⟨((543064403851170282556062514200633169687543268612092288618735916935043652444207263936823224307757483485222394348093063766577677456352919653251460392815513923276151604788721 : Rat) / (859165191650390625 * 2 ^ 507)), ((543064403851497698861389237512916566262160007025977293014216986917059018931678914649630610682871605167696253035270557408831703918048813849937100170813535218618707556024847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G027082P02AtanValue : QI := ⟨((1658695583841 : Rat) / 1099511627776), ((1658695583843 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cf1e9392680b92a5 : q11EdgeS001G027082P02AtanSeries.lo = N3.frac (1174342395780033516395763711107426250366375668601211184552004944680812371794266545149032073675508078694651842979303986334609239449236034320621113142588474053) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G027082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fafe14661dfa2ae4 : q11EdgeS001G027082P02AtanSeries.hi = N3.frac (1174342395797199560290109499145553697955405480423201812562379736336933312089564315848098150469300259752918468479950339239945659964821128204702661489781112123) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G027082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P02AtanSeries_exact : atser q11EdgeS001G027082P02AtanRatio = q11EdgeS001G027082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G027082P02AtanRatio q11EdgeS001G027082P02AtanDown q11EdgeS001G027082P02AtanUp q11EdgeS001G027082P02AtanH0 q11EdgeS001G027082P02AtanP6 q11EdgeS001G027082P02AtanSeries
    q11EdgeS001G027082P02AtanDown_exact q11EdgeS001G027082P02AtanUp_exact q11EdgeS001G027082P02AtanH0_exact q11EdgeS001G027082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P02AtanDown = N3.frac (34250833427) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G027082P02AtanUp = N3.frac (68501666855) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G027082P02AtanH0 = N3.frac (8726509828944368487188134957904600453979264401707664602093854170649606637766265431365894238792505985781051247141964443757) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_df4341c3f9d83cf0
  have hBridge7 : q11EdgeS001G027082P02AtanP6 = N3.frac (2606475961528295219666372043904300156793465833480962530097891212524621331842738798376900175770252750103138709916931242428457521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9242fee5edb35979
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (34250833427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34250833427 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G027082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (34250833427 : Int) * (8726509828944368487188134957904600453979264401707664602093854170649606637766265431365894238792505985781051247141964443757 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (298890234550251828304388794053986127106232364334880034635500834619348909333205884649581544661781084134887216758810033984677717065239 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanH0) = N3.frac (298890234550251828304388794053986127106232364334880034635500834619348909333205884649581544661781084134887216758810033984677717065239) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34250833427 : Int) * (2606475961528295219666372043904300156793465833480962530097891212524621331842738798376900175770252750103138709916931242428457521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (89273973989785299916073283389175715399342980704572167194011345924147861373196537542677345884913948365471261023240484991429253516316354467 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanP6) = N3.frac (89273973989785299916073283389175715399342980704572167194011345924147861373196537542677345884913948365471261023240484991429253516316354467) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (89273973989785299916073283389175715399342980704572167194011345924147861373196537542677345884913948365471261023240484991429253516316354467 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (89273973989785299916073283389175715399342980704572167194011345924147861373196537542677345884913948365471261023240484991429253516316354467 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanP6) / (13 : Rat)) = N3.frac (89273973989785299916073283389175715399342980704572167194011345924147861373196537542677345884913948365471261023240484991429253516316354467) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((298890234550251828304388794053986127106232364334880034635500834619348909333205884649581544661781084134887216758810033984677717065239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (89273973989785299916073283389175715399342980704572167194011345924147861373196537542677345884913948365471261023240484991429253516316354467 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1174342395780033516395763711107426250366375668601211184552004944680812371794266545149032073675508078694651842979303986334609239449236034320621113142588474053 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanH0) - ((q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanP6) / (13 : Rat))) = N3.frac (1174342395780033516395763711107426250366375668601211184552004944680812371794266545149032073675508078694651842979303986334609239449236034320621113142588474053) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((298890234550251828304388794053986127106232364334880034635500834619348909333205884649581544661781084134887216758810033984677717065239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (89273973989785299916073283389175715399342980704572167194011345924147861373196537542677345884913948365471261023240484991429253516316354467 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1174342395780034135064403460319554668754229555588918901998861227365931026292893799493711389927513249448658825432966159050448130505797024925347981214924930363 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanH0) + ((q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanP6) / (13 : Rat))) = N3.frac (1174342395780034135064403460319554668754229555588918901998861227365931026292893799493711389927513249448658825432966159050448130505797024925347981214924930363) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((68501666855 : Int) * 549755813888 - (34250833427 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G027082P02AtanUp - q11EdgeS001G027082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1174342395780034135064403460319554668754229555588918901998861227365931026292893799493711389927513249448658825432966159050448130505797024925347981214924930363 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1174342395797199560290109499145553697955405480423201812562379736336933312089564315848098150469300259752918468479950339239945659964821128204702661489781112123 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanH0) + ((q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G027082P02AtanUp - q11EdgeS001G027082P02AtanDown)) = N3.frac (1174342395797199560290109499145553697955405480423201812562379736336933312089564315848098150469300259752918468479950339239945659964821128204702661489781112123) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G027082P02AtanSeries.lo = N3.frac (1174342395780033516395763711107426250366375668601211184552004944680812371794266545149032073675508078694651842979303986334609239449236034320621113142588474053) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf1e9392680b92a5
  have hBridge52 : q11EdgeS001G027082P02AtanSeries.hi = N3.frac (1174342395797199560290109499145553697955405480423201812562379736336933312089564315848098150469300259752918468479950339239945659964821128204702661489781112123) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fafe14661dfa2ae4
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1174342395780033516395763711107426250366375668601211184552004944680812371794266545149032073675508078694651842979303986334609239449236034320621113142588474053 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1174342395780033516395763711107426250366375668601211184552004944680812371794266545149032073675508078694651842979303986334609239449236034320621113142588474053 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanH0) - ((q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanP6) / (13 : Rat))) = q11EdgeS001G027082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1174342395797199560290109499145553697955405480423201812562379736336933312089564315848098150469300259752918468479950339239945659964821128204702661489781112123 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1174342395797199560290109499145553697955405480423201812562379736336933312089564315848098150469300259752918468479950339239945659964821128204702661489781112123 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanH0) + ((q11EdgeS001G027082P02AtanDown * q11EdgeS001G027082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G027082P02AtanUp - q11EdgeS001G027082P02AtanDown)) = q11EdgeS001G027082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8d76206475c1f612 : q11EdgeS001G027082P02AtanShifted.lo = N3.frac (1174342395780033516395763711107426250366375668601211184552004944680812371794266545149032073675508078694651842979303986334609239449236034320621113142588474053) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G027082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e509281506aba5d : q11EdgeS001G027082P02AtanShifted.hi = N3.frac (1174342395797199560290109499145553697955405480423201812562379736336933312089564315848098150469300259752918468479950339239945659964821128204702661489781112123) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G027082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P02AtanShifted_exact : atanS q11EdgeS001G027082P02AtanReduced = q11EdgeS001G027082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G027082P02AtanReduced q11EdgeS001G027082P02AtanRatio q11EdgeS001G027082P02AtanIndex q11EdgeS001G027082P02AtanSeries q11EdgeS001G027082P02AtanShifted
    q11EdgeS001G027082P02AtanIndex_exact q11EdgeS001G027082P02AtanRatio_exact q11EdgeS001G027082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P02AtanSeries.lo = N3.frac (1174342395780033516395763711107426250366375668601211184552004944680812371794266545149032073675508078694651842979303986334609239449236034320621113142588474053) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf1e9392680b92a5
  have hBridge5 : q11EdgeS001G027082P02AtanSeries.hi = N3.frac (1174342395797199560290109499145553697955405480423201812562379736336933312089564315848098150469300259752918468479950339239945659964821128204702661489781112123) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fafe14661dfa2ae4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1174342395780033516395763711107426250366375668601211184552004944680812371794266545149032073675508078694651842979303986334609239449236034320621113142588474053 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1174342395780033516395763711107426250366375668601211184552004944680812371794266545149032073675508078694651842979303986334609239449236034320621113142588474053 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G027082P02AtanSeries.lo) = N3.frac (1174342395780033516395763711107426250366375668601211184552004944680812371794266545149032073675508078694651842979303986334609239449236034320621113142588474053) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1174342395797199560290109499145553697955405480423201812562379736336933312089564315848098150469300259752918468479950339239945659964821128204702661489781112123 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1174342395797199560290109499145553697955405480423201812562379736336933312089564315848098150469300259752918468479950339239945659964821128204702661489781112123 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G027082P02AtanSeries.hi) = N3.frac (1174342395797199560290109499145553697955405480423201812562379736336933312089564315848098150469300259752918468479950339239945659964821128204702661489781112123) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G027082P02AtanShifted.lo = N3.frac (1174342395780033516395763711107426250366375668601211184552004944680812371794266545149032073675508078694651842979303986334609239449236034320621113142588474053) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d76206475c1f612
  have hBridge17 : q11EdgeS001G027082P02AtanShifted.hi = N3.frac (1174342395797199560290109499145553697955405480423201812562379736336933312089564315848098150469300259752918468479950339239945659964821128204702661489781112123) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e509281506aba5d
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1174342395780033516395763711107426250366375668601211184552004944680812371794266545149032073675508078694651842979303986334609239449236034320621113142588474053 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1174342395780033516395763711107426250366375668601211184552004944680812371794266545149032073675508078694651842979303986334609239449236034320621113142588474053 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G027082P02AtanSeries.lo) = q11EdgeS001G027082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1174342395797199560290109499145553697955405480423201812562379736336933312089564315848098150469300259752918468479950339239945659964821128204702661489781112123 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1174342395797199560290109499145553697955405480423201812562379736336933312089564315848098150469300259752918468479950339239945659964821128204702661489781112123 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G027082P02AtanSeries.hi) = q11EdgeS001G027082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G027082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_403a0cce7ee2270c : q11EdgeS001G027082P02AtanPositive.lo = N3.frac (543064403851170282556062514200633169687543268612092288618735916935043652444207263936823224307757483485222394348093063766577677456352919653251460392815513923276151604788721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G027082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a24fef66ce31de4 : q11EdgeS001G027082P02AtanPositive.hi = N3.frac (543064403851497698861389237512916566262160007025977293014216986917059018931678914649630610682871605167696253035270557408831703918048813849937100170813535218618707556024847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G027082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P02AtanPositive_exact : atanP q11EdgeS001G027082P02AtanMagnitude = q11EdgeS001G027082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G027082P02AtanMagnitude q11EdgeS001G027082P02AtanReduced q11EdgeS001G027082P02AtanShifted q11EdgeS001G027082P02AtanPositive
    q11EdgeS001G027082P02AtanReduced_exact q11EdgeS001G027082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P02AtanMagnitude = N3.frac (595204416917636104229) (37082367887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt7 : (1 : Int) * 37082367887500000000 < (595204416917636104229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 558122049030136104228 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G027082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G027082P02AtanShifted.lo = N3.frac (1174342395780033516395763711107426250366375668601211184552004944680812371794266545149032073675508078694651842979303986334609239449236034320621113142588474053) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d76206475c1f612
  have hBridge24 : q11EdgeS001G027082P02AtanShifted.hi = N3.frac (1174342395797199560290109499145553697955405480423201812562379736336933312089564315848098150469300259752918468479950339239945659964821128204702661489781112123) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e509281506aba5d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1174342395797199560290109499145553697955405480423201812562379736336933312089564315848098150469300259752918468479950339239945659964821128204702661489781112123 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (543064403851170282556062514200633169687543268612092288618735916935043652444207263936823224307757483485222394348093063766577677456352919653251460392815513923276151604788721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082P02AtanShifted.hi) = N3.frac (543064403851170282556062514200633169687543268612092288618735916935043652444207263936823224307757483485222394348093063766577677456352919653251460392815513923276151604788721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1174342395780033516395763711107426250366375668601211184552004944680812371794266545149032073675508078694651842979303986334609239449236034320621113142588474053 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (543064403851497698861389237512916566262160007025977293014216986917059018931678914649630610682871605167696253035270557408831703918048813849937100170813535218618707556024847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082P02AtanShifted.lo) = N3.frac (543064403851497698861389237512916566262160007025977293014216986917059018931678914649630610682871605167696253035270557408831703918048813849937100170813535218618707556024847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G027082P02AtanPositive.lo = N3.frac (543064403851170282556062514200633169687543268612092288618735916935043652444207263936823224307757483485222394348093063766577677456352919653251460392815513923276151604788721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_403a0cce7ee2270c
  have hBridge46 : q11EdgeS001G027082P02AtanPositive.hi = N3.frac (543064403851497698861389237512916566262160007025977293014216986917059018931678914649630610682871605167696253035270557408831703918048813849937100170813535218618707556024847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a24fef66ce31de4
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (543064403851170282556062514200633169687543268612092288618735916935043652444207263936823224307757483485222394348093063766577677456352919653251460392815513923276151604788721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (543064403851170282556062514200633169687543268612092288618735916935043652444207263936823224307757483485222394348093063766577677456352919653251460392815513923276151604788721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082P02AtanShifted.hi) = q11EdgeS001G027082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (543064403851497698861389237512916566262160007025977293014216986917059018931678914649630610682871605167696253035270557408831703918048813849937100170813535218618707556024847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (543064403851497698861389237512916566262160007025977293014216986917059018931678914649630610682871605167696253035270557408831703918048813849937100170813535218618707556024847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082P02AtanShifted.lo) = q11EdgeS001G027082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G027082P02AtanValue_exact : atanI q11EdgeS001G027082P02AtanArgument = q11EdgeS001G027082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G027082P02AtanArgument q11EdgeS001G027082P02AtanMagnitude q11EdgeS001G027082P02AtanPositive q11EdgeS001G027082P02AtanValue
    q11EdgeS001G027082P02AtanMagnitude_exact q11EdgeS001G027082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P02AtanArgument = N3.frac (595204416917636104229) (37082367887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt7 : (0 : Int) * 37082367887500000000 ≤ (595204416917636104229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595204416917636104229 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G027082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082P02AtanPositive.lo = N3.frac (543064403851170282556062514200633169687543268612092288618735916935043652444207263936823224307757483485222394348093063766577677456352919653251460392815513923276151604788721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_403a0cce7ee2270c
  have hBridge10 : q11EdgeS001G027082P02AtanPositive.hi = N3.frac (543064403851497698861389237512916566262160007025977293014216986917059018931678914649630610682871605167696253035270557408831703918048813849937100170813535218618707556024847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a24fef66ce31de4
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1658695583841 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (543064403851170282556062514200633169687543268612092288618735916935043652444207263936823224307757483485222394348093063766577677456352919653251460392815513923276151604788721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15293232351362806258290448877381467463632890994078533027316774550732246579432463903728642626093896705265718097417040726680324232800578969399747583110225742201263275114496 rfl
  have hInt13 : (543064403851170282556062514200633169687543268612092288618735916935043652444207263936823224307757483485222394348093063766577677456352919653251460392815513923276151604788721 : Int) * 1099511627776 < ((1658695583841 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 344691826078035901101924711995663463717027853546961148228237082079859420556916572533568479709893292647423956430234188273832838172251685508352165320364974257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G027082P02AtanPositive.lo) = N3.frac (1658695583841) 1099511627776 := root129_rdn_cert (1658695583841 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1658695583843 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (543064403851497698861389237512916566262160007025977293014216986917059018931678914649630610682871605167696253035270557408831703918048813849937100170813535218618707556024847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15306208752153467499159031179329233069661729405344966291649569605294765335643511524323589151474883058900457196381460315597503521448010962227499628840767210190240871350271 rfl
  have hInt17 : (543064403851497698861389237512916566262160007025977293014216986917059018931678914649630610682871605167696253035270557408831703918048813849937100170813535218618707556024847 : Int) * 1099511627776 ≤ (1658695583843 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 344678849677245239861056129693715698110999015135694714963904287025296901800705524912973533184512306293789217331269768684915658883604253515524413274634432789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G027082P02AtanPositive.hi) = N3.frac (1658695583843) 1099511627776 := root129_rup_cert (1658695583843 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G027082P02AtanValue.lo = N3.frac (1658695583841) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G027082P02AtanValue.hi = N3.frac (1658695583843) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1658695583841 : Int) * 1099511627776 = (1658695583841 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G027082P02AtanPositive.lo) = q11EdgeS001G027082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1658695583843 : Int) * 1099511627776 = (1658695583843 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G027082P02AtanPositive.hi) = q11EdgeS001G027082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G027082P02 : EV := ⟨⟨((-137040692289 : Rat) / 274877906944), ((-548162769153 : Rat) / 1099511627776)⟩, ⟨((353798608107 : Rat) / 549755813888), ((707597216215 : Rat) / 1099511627776)⟩, ⟨((1658695583841 : Rat) / 1099511627776), ((1658695583843 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G027082P02AtU_exact : edge q11EdgeS001G027082P02U q11EdgeS001G027082Y = q11EdgeS001G027082P02 := by
  refine q11Edge082_exact q11EdgeS001G027082P02U q11EdgeS001G027082Y q11EdgeS001G027082P02LogArgument q11EdgeS001G027082P02AtanArgument q11EdgeS001G027082P02LogValue q11EdgeS001G027082P02AtanValue q11EdgeS001G027082P02
    q11EdgeS001G027082P02LogArgument_exact q11EdgeS001G027082P02AtanArgument_exact q11EdgeS001G027082P02LogValue_exact q11EdgeS001G027082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P02U = N3.frac (595204416917636104229) (313339100403512605000) := rfl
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
  have hInt18 : (0 : Int) * 313339100403512605000 ≤ (595204416917636104229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595204416917636104229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G027082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62667820080702521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62667820080702520 rfl
  have hInt22 : (0 : Int) * 62667820080702521 ≤ (7416473577500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7416473577500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G027082P02LogValue.lo = N3.frac (353798608107) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G027082P02LogValue.hi = N3.frac (707597216215) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (353798608107 : Int) * (549755813888 : Int) = (353798608107 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P02LogValue.lo) = N3.frac (353798608107) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (707597216215 : Int) * (1099511627776 : Int) = (707597216215 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P02LogValue.hi) = N3.frac (707597216215) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G027082P02AtanValue.lo = N3.frac (1658695583841) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G027082P02AtanValue.hi = N3.frac (1658695583843) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((353798608107 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-195957205781 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P02LogValue.lo) - (1 : Rat)) = N3.frac (-195957205781) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172259992165266821375842058240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (595204416917636104229 : Int) * (-195957205781 : Int) * (172259992165266821375842058240000 : Int) = (-116634594407689335804477317347849 : Int) * 313339100403512605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P02LogValue.lo) - (1 : Rat))) = N3.frac (-116634594407689335804477317347849) (172259992165266821375842058240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7416473577500000 : Int) * (1658695583841 : Int) * (2153249902065835267198025728 : Int) = (384427249083522264411796875 : Int) * 62667820080702521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G027082Y * q11EdgeS001G027082P02AtanValue.lo) = N3.frac (384427249083522264411796875) (2153249902065835267198025728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172259992165266821375842058240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172259992165266821375842058240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-116634594407689335804477317347849 : Int) * 2153249902065835267198025728 + (384427249083522264411796875 : Int) * 172259992165266821375842058240000) * (172259992165266821375842058240000 : Int) = (-85880414481007554651533567347849 : Int) * 172259992165266821375842058240000 * 2153249902065835267198025728 := rfl
  have hBridge57 : ((q11EdgeS001G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P02AtanValue.lo)) = N3.frac (-85880414481007554651533567347849) (172259992165266821375842058240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((707597216215 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-391914411561 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P02LogValue.hi) - (1 : Rat)) = N3.frac (-391914411561) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344519984330533642751684116480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (595204416917636104229 : Int) * (-391914411561 : Int) * (344519984330533642751684116480000 : Int) = (-233269188814783467192036998591469 : Int) * 313339100403512605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P02LogValue.hi) - (1 : Rat))) = N3.frac (-233269188814783467192036998591469) (344519984330533642751684116480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7416473577500000 : Int) * (1658695583843 : Int) * (2153249902065835267198025728 : Int) = (384427249083985794010390625 : Int) * 62667820080702521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G027082Y * q11EdgeS001G027082P02AtanValue.hi) = N3.frac (384427249083985794010390625) (2153249902065835267198025728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344519984330533642751684116480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344519984330533642751684116480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-233269188814783467192036998591469 : Int) * 2153249902065835267198025728 + (384427249083985794010390625 : Int) * 344519984330533642751684116480000) * (344519984330533642751684116480000 : Int) = (-171760828961345740150374498591469 : Int) * 344519984330533642751684116480000 * 2153249902065835267198025728 := rfl
  have hBridge77 : ((q11EdgeS001G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P02AtanValue.hi)) = N3.frac (-171760828961345740150374498591469) (344519984330533642751684116480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172259992165266821375842058240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-548162769156 : Int) * 172259992165266821375842058240000 ≤ (-85880414481007554651533567347849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13346555530643396791450443186176 rfl
  have hInt80 : (-85880414481007554651533567347849 : Int) * 1099511627776 < ((-548162769156 : Int)+1) * 172259992165266821375842058240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158913436634623424584391615053823 rfl
  have hBridge81 : (rdn ((q11EdgeS001G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P02AtanValue.lo))) = N3.frac (-548162769156) 1099511627776 := root129_rdn_cert (-548162769156 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344519984330533642751684116480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-548162769153 : Int)-1) * 344519984330533642751684116480000 < (-171760828961345740150374498591469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73632309060341724448787640877055 rfl
  have hInt84 : (-171760828961345740150374498591469 : Int) * 1099511627776 ≤ (-548162769153 : Int) * 344519984330533642751684116480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 270887675270191918302896475602944 rfl
  have hBridge85 : (rup ((q11EdgeS001G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P02AtanValue.hi))) = N3.frac (-548162769153) 1099511627776 := root129_rup_cert (-548162769153 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G027082P02.g.lo = N3.frac (-137040692289) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-548162769156 : Int) * 274877906944 = (-137040692289 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P02AtanValue.lo))) = q11EdgeS001G027082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G027082P02.g.hi = N3.frac (-548162769153) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-548162769153 : Int) * 1099511627776 = (-548162769153 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P02AtanValue.hi))) = q11EdgeS001G027082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G027082P02.l.lo = N3.frac (353798608107) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (353798608107 : Int) * 549755813888 = (353798608107 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P02LogValue.lo) = q11EdgeS001G027082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G027082P02.l.hi = N3.frac (707597216215) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (707597216215 : Int) * 1099511627776 = (707597216215 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P02LogValue.hi) = q11EdgeS001G027082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G027082P02.a.lo = N3.frac (1658695583841) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1658695583841 : Int) * 1099511627776 = (1658695583841 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G027082P02AtanValue.lo = q11EdgeS001G027082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G027082P02.a.hi = N3.frac (1658695583843) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1658695583843 : Int) * 1099511627776 = (1658695583843 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G027082P02AtanValue.hi = q11EdgeS001G027082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G027082P02_exact : edge (q11EdgeS001G027082X - pinnedEdge 2) q11EdgeS001G027082Y = q11EdgeS001G027082P02 := by
  rw [q11EdgeS001G027082P02U_exact]
  exact q11EdgeS001G027082P02AtU_exact

end Li2Lean.P0.Q11Data
end
