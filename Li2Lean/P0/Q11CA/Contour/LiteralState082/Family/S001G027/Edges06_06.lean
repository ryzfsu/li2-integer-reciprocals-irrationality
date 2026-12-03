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
def q11EdgeS001G027082P06U : Rat := ((438534866715879801729 : Rat) / 313339100403512605000)
def q11EdgeS001G027082P06LogArgument : Rat := ((193687931333658353571807307151552351389441 : Rat) / 98181391841682553141533422393886025000000)
def q11EdgeS001G027082P06AtanArgument : Rat := ((438534866715879801729 : Rat) / 37082367887500000000)
theorem q11EdgeS001G027082P06U_exact : q11EdgeS001G027082X - pinnedEdge 6 = q11EdgeS001G027082P06U := by
  have hBridge1 : q11EdgeS001G027082X = N3.frac (751873967119392406729) (313339100403512605000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751873967119392406729 : Int) * 32 - (32 : Int) * 313339100403512605000) * (313339100403512605000 : Int) = (438534866715879801729 : Int) * 313339100403512605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G027082X - pinnedEdge 6) = N3.frac (438534866715879801729) (313339100403512605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G027082P06U = N3.frac (438534866715879801729) (313339100403512605000) := rfl
  have hInt9 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (438534866715879801729 : Int) * 313339100403512605000 = (438534866715879801729 : Int) * 313339100403512605000 := rfl
  have hBridge12 : (q11EdgeS001G027082X - pinnedEdge 6) = q11EdgeS001G027082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G027082P06LogArgument_exact : q11EdgeS001G027082P06U ^ 2 + q11EdgeS001G027082Y ^ 2 = q11EdgeS001G027082P06LogArgument := by
  have hBridge1 : q11EdgeS001G027082P06U = N3.frac (438534866715879801729) (313339100403512605000) := rfl
  have hInt2 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (438534866715879801729 : Int) * (438534866715879801729 : Int) * (98181391841682553141533422393886025000000 : Int) = (192312829325514462359151057151552351389441 : Int) * 313339100403512605000 * 313339100403512605000 := rfl
  have hBridge6 : (q11EdgeS001G027082P06U * q11EdgeS001G027082P06U) = N3.frac (192312829325514462359151057151552351389441) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P06U ^ 2) = (q11EdgeS001G027082P06U * q11EdgeS001G027082P06U) := pow_two q11EdgeS001G027082P06U
  have hBridge8 : (q11EdgeS001G027082P06U ^ 2) = N3.frac (192312829325514462359151057151552351389441) (98181391841682553141533422393886025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((192312829325514462359151057151552351389441 : Int) * 3927255673667302125661336895755441 + (55004080325755648506250000000000 : Int) * 98181391841682553141533422393886025000000) * (98181391841682553141533422393886025000000 : Int) = (193687931333658353571807307151552351389441 : Int) * 98181391841682553141533422393886025000000 * 3927255673667302125661336895755441 := rfl
  have hBridge21 : ((q11EdgeS001G027082P06U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = N3.frac (193687931333658353571807307151552351389441) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G027082P06LogArgument = N3.frac (193687931333658353571807307151552351389441) (98181391841682553141533422393886025000000) := rfl
  have hInt23 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (193687931333658353571807307151552351389441 : Int) * 98181391841682553141533422393886025000000 = (193687931333658353571807307151552351389441 : Int) * 98181391841682553141533422393886025000000 := rfl
  have hBridge26 : ((q11EdgeS001G027082P06U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = q11EdgeS001G027082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G027082P06AtanArgument_exact : q11EdgeS001G027082P06U / q11EdgeS001G027082Y = q11EdgeS001G027082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G027082P06U = N3.frac (438534866715879801729) (313339100403512605000) := rfl
  have hBridge2 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7416473577500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (438534866715879801729 : Int) * 62667820080702521 * (37082367887500000000 : Int) = (438534866715879801729 : Int) * 313339100403512605000 * (7416473577500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G027082P06U / q11EdgeS001G027082Y) = N3.frac (438534866715879801729) (37082367887500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G027082P06AtanArgument = N3.frac (438534866715879801729) (37082367887500000000) := rfl
  have hInt10 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (438534866715879801729 : Int) * 37082367887500000000 = (438534866715879801729 : Int) * 37082367887500000000 := rfl
  have hBridge13 : (q11EdgeS001G027082P06U / q11EdgeS001G027082Y) = q11EdgeS001G027082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G027082P06LogK : Int := 1
def q11EdgeS001G027082P06LogDown : Rat := ((1084534088723 : Rat) / 1099511627776)
def q11EdgeS001G027082P06LogUp : Rat := ((271133522181 : Rat) / 274877906944)
def q11EdgeS001G027082P06LogY : Rat := ((-14977539053 : Rat) / 2184045716499)
theorem q11EdgeS001G027082P06LogK_exact : logRed q11EdgeS001G027082P06LogArgument = q11EdgeS001G027082P06LogK := by
  have hBridge1 : q11EdgeS001G027082P06LogArgument = N3.frac (193687931333658353571807307151552351389441) (98181391841682553141533422393886025000000) := rfl
  have hInt2 : (98181391841682553141533422393886025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (46170581917440936908008451499829709300161 : Int) * 193687931333658353571807307151552351389441 + (-91083293201632572713808033351269389071603 : Int) * 98181391841682553141533422393886025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G027082P06LogArgument.num = (193687931333658353571807307151552351389441 : Int) ∧ q11EdgeS001G027082P06LogArgument.den = (98181391841682553141533422393886025000000 : Nat) := N3.canonical hInt2 (46170581917440936908008451499829709300161) (-91083293201632572713808033351269389071603) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 193687931333658353571807307151552351389441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (193687931333658353571807307151552351389441 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 193687931333658353571807307151552351389441 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98181391841682553141533422393886025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98181391841682553141533422393886025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98181391841682553141533422393886025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (196362783683365106283066844787772050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (193687931333658353571807307151552351389441 : Int) * 1 * (196362783683365106283066844787772050000000 : Int) = (193687931333658353571807307151552351389441 : Int) * 98181391841682553141533422393886025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G027082P06LogArgument / pow2z (1 : Int)) = N3.frac (193687931333658353571807307151552351389441) (196362783683365106283066844787772050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (196362783683365106283066844787772050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196362783683365106283066844787772049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (193687931333658353571807307151552351389441 : Int) * 3 ≤ (4 : Int) * 196362783683365106283066844787772050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 204387340732485364416845457696431145831677 rfl
  have hBridge42 : (q11EdgeS001G027082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (196362783683365106283066844787772050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196362783683365106283066844787772049999999 rfl
  have hInt45 : (2 : Int) * 196362783683365106283066844787772050000000 ≤ (193687931333658353571807307151552351389441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188338226634244848149288231879112954168323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G027082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G027082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G027082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 193687931333658353571807307151552351389441 : Int) - (Nat.log2 98181391841682553141533422393886025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G027082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G027082P06LogDown_exact : rdn (q11EdgeS001G027082P06LogArgument / pow2z q11EdgeS001G027082P06LogK) = q11EdgeS001G027082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G027082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G027082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P06LogArgument = N3.frac (193687931333658353571807307151552351389441) (98181391841682553141533422393886025000000) := rfl
  have hInt10 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196362783683365106283066844787772050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193687931333658353571807307151552351389441 : Int) * 1 * (196362783683365106283066844787772050000000 : Int) = (193687931333658353571807307151552351389441 : Int) * 98181391841682553141533422393886025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P06LogArgument / pow2z q11EdgeS001G027082P06LogK) = N3.frac (193687931333658353571807307151552351389441) (196362783683365106283066844787772050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196362783683365106283066844787772050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1084534088723 : Int) * 196362783683365106283066844787772050000000 ≤ (193687931333658353571807307151552351389441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86861995996053790813289221285017058713216 rfl
  have hInt18 : (193687931333658353571807307151552351389441 : Int) * 1099511627776 < ((1084534088723 : Int)+1) * 196362783683365106283066844787772050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109500787687311315469777623502754991286783 rfl
  have hBridge19 : (rdn (q11EdgeS001G027082P06LogArgument / pow2z q11EdgeS001G027082P06LogK)) = N3.frac (1084534088723) 1099511627776 := root129_rdn_cert (1084534088723 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082P06LogDown = N3.frac (1084534088723) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1084534088723 : Int) * 1099511627776 = (1084534088723 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G027082P06LogArgument / pow2z q11EdgeS001G027082P06LogK)) = q11EdgeS001G027082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082P06LogUp_exact : rup (q11EdgeS001G027082P06LogArgument / pow2z q11EdgeS001G027082P06LogK) = q11EdgeS001G027082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G027082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G027082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P06LogArgument = N3.frac (193687931333658353571807307151552351389441) (98181391841682553141533422393886025000000) := rfl
  have hInt10 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196362783683365106283066844787772050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193687931333658353571807307151552351389441 : Int) * 1 * (196362783683365106283066844787772050000000 : Int) = (193687931333658353571807307151552351389441 : Int) * 98181391841682553141533422393886025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P06LogArgument / pow2z q11EdgeS001G027082P06LogK) = N3.frac (193687931333658353571807307151552351389441) (196362783683365106283066844787772050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196362783683365106283066844787772050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1084534088724 : Int)-1) * 196362783683365106283066844787772050000000 < (193687931333658353571807307151552351389441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86861995996053790813289221285017058713215 rfl
  have hInt18 : (193687931333658353571807307151552351389441 : Int) * 1099511627776 ≤ (1084534088724 : Int) * 196362783683365106283066844787772050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109500787687311315469777623502754991286784 rfl
  have hBridge19 : (rup (q11EdgeS001G027082P06LogArgument / pow2z q11EdgeS001G027082P06LogK)) = N3.frac (1084534088724) 1099511627776 := root129_rup_cert (1084534088724 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082P06LogUp = N3.frac (271133522181) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1084534088724 : Int) * 274877906944 = (271133522181 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G027082P06LogArgument / pow2z q11EdgeS001G027082P06LogK)) = q11EdgeS001G027082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082P06LogY_exact : logCoordinate q11EdgeS001G027082P06LogDown = q11EdgeS001G027082P06LogY := by
  have hBridge1 : q11EdgeS001G027082P06LogDown = N3.frac (1084534088723) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1084534088723 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-14977539053 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G027082P06LogDown - (1 : Rat)) = N3.frac (-14977539053) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1084534088723 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2184045716499 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G027082P06LogDown + (1 : Rat)) = N3.frac (2184045716499) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-14977539053 : Int) * 1099511627776 * (2184045716499 : Int) = (-14977539053 : Int) * 1099511627776 * (2184045716499 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G027082P06LogDown - (1 : Rat)) / (q11EdgeS001G027082P06LogDown + (1 : Rat))) = N3.frac (-14977539053) (2184045716499) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G027082P06LogDown = ((q11EdgeS001G027082P06LogDown - (1 : Rat)) / (q11EdgeS001G027082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G027082P06LogDown = N3.frac (-14977539053) (2184045716499) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G027082P06LogY = N3.frac (-14977539053) (2184045716499) := rfl
  have hInt23 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-14977539053 : Int) * 2184045716499 = (-14977539053 : Int) * 2184045716499 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G027082P06LogDown = q11EdgeS001G027082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G027082P06LogH0 : Rat := ((316930131511080529387773796835645903066701032592995769947361040698018193082876598150539822294380432311093285599318433250875684 : Rat) / 316925163241024561308731453179615168364874329483074666364014732557872512523004910026995687744286257335199282695553391074241795)
def q11EdgeS001G027082P06LogH1 : Rat := ((22147477699462667733446870945720125412981429617539949790509641502841542330906253031465295795467120121 : Rat) / 66440558291311400639336240525558041709582651357093020970858772171152530448790901283790886250682726795)
def q11EdgeS001G027082P06LogH2 : Rat := ((2785828699064099092068800946249662800191434026321097301655247442682985745184 : Rat) / 13928675593057895440482998599558759430968096475861022678555726432343046211795)
def q11EdgeS001G027082P06LogH3 : Rat := ((83432299852652340448148882281666350893401491590285 : Rat) / 584004736763380361838232699301483231365166632939359)
def q11EdgeS001G027082P06LogH4 : Rat := ((1943430798126618161119196 : Rat) / 17490204203111311029662337)
def q11EdgeS001G027082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082P06LogP1 : Rat := ((224326676084140136809 : Rat) / 4770055691757630280817001)
def q11EdgeS001G027082P06LogP2 : Rat := ((50322457602958730424175996390237236702481 : Rat) / 22753431302469364746944131141616229793448050634001)
def q11EdgeS001G027082P06LogP3 : Rat := ((11288669646456798228513521090281037098261214931268867369723129 : Rat) / 108535134491360224211555833243315008552998154357358618274460205966309451001)
def q11EdgeS001G027082P06LogP4 : Rat := ((2532349739201578932649607272293877467328177026959216479670368601340184058511555361 : Rat) / 517718636036192732254568107991361363970773906678646916656042380554435302198370659354214698057268001)
def q11EdgeS001G027082P06LogP5 : Rat := ((568073599677629349417570593921062580147956718951398663197794719896324816414307789155513164981917383049 : Rat) / 2469546726553438140068037297503494818427592177790192205433881032918487110568869428781784579825607200014539865160156294085001)
def q11EdgeS001G027082P06LogP6 : Rat := ((127434062386835053909342979086445829233508308194533073460386266588055771841706509531566781579212330924180031744878117550641 : Rat) / 11779875419057651795577383356320117381661290359456688725048879683993241411367590710728591124566441814257035084172708907181159200097785503854019902001)
theorem q11EdgeS001G027082P06LogH6_exact : hsum (q11EdgeS001G027082P06LogY ^ 2) 6 0 = q11EdgeS001G027082P06LogH6 := by
  have hBridge1 : q11EdgeS001G027082P06LogY = N3.frac (-14977539053) (2184045716499) := rfl
  have hInt2 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14977539053 : Int) * (-14977539053 : Int) * (4770055691757630280817001 : Int) = (224326676084140136809 : Int) * 2184045716499 * 2184045716499 := rfl
  have hBridge6 : (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) = N3.frac (224326676084140136809) (4770055691757630280817001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P06LogY ^ 2) = (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) := pow_two q11EdgeS001G027082P06LogY
  have hBridge8 : (q11EdgeS001G027082P06LogY ^ 2) = N3.frac (224326676084140136809) (4770055691757630280817001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G027082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G027082P06LogH5_exact : hsum (q11EdgeS001G027082P06LogY ^ 2) 5 1 = q11EdgeS001G027082P06LogH5 := by
  have hBridge1 : q11EdgeS001G027082P06LogY = N3.frac (-14977539053) (2184045716499) := rfl
  have hInt2 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14977539053 : Int) * (-14977539053 : Int) * (4770055691757630280817001 : Int) = (224326676084140136809 : Int) * 2184045716499 * 2184045716499 := rfl
  have hBridge6 : (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) = N3.frac (224326676084140136809) (4770055691757630280817001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P06LogY ^ 2) = (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) := pow_two q11EdgeS001G027082P06LogY
  have hBridge8 : (q11EdgeS001G027082P06LogY ^ 2) = N3.frac (224326676084140136809) (4770055691757630280817001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (224326676084140136809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4770055691757630280817001 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G027082P06LogY ^ 2) * q11EdgeS001G027082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082P06LogY ^ 2) * q11EdgeS001G027082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082P06LogY ^ 2) * q11EdgeS001G027082P06LogH6)) = q11EdgeS001G027082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P06LogY ^ 2) 5 0 q11EdgeS001G027082P06LogH6 q11EdgeS001G027082P06LogH5 q11EdgeS001G027082P06LogH6_exact hBridge32
theorem q11EdgeS001G027082P06LogH4_exact : hsum (q11EdgeS001G027082P06LogY ^ 2) 4 2 = q11EdgeS001G027082P06LogH4 := by
  have hBridge1 : q11EdgeS001G027082P06LogY = N3.frac (-14977539053) (2184045716499) := rfl
  have hInt2 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14977539053 : Int) * (-14977539053 : Int) * (4770055691757630280817001 : Int) = (224326676084140136809 : Int) * 2184045716499 * 2184045716499 := rfl
  have hBridge6 : (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) = N3.frac (224326676084140136809) (4770055691757630280817001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P06LogY ^ 2) = (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) := pow_two q11EdgeS001G027082P06LogY
  have hBridge8 : (q11EdgeS001G027082P06LogY ^ 2) = N3.frac (224326676084140136809) (4770055691757630280817001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P06LogH4 = N3.frac (1943430798126618161119196) (17490204203111311029662337) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52470612609333933088987011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (224326676084140136809 : Int) * (1 : Int) * (52470612609333933088987011 : Int) = (224326676084140136809 : Int) * 4770055691757630280817001 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G027082P06LogY ^ 2) * q11EdgeS001G027082P06LogH5) = N3.frac (224326676084140136809) (52470612609333933088987011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52470612609333933088987011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17490204203111311029662337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52470612609333933088987011 + (224326676084140136809 : Int) * 9) * (17490204203111311029662337 : Int) = (1943430798126618161119196 : Int) * 9 * 52470612609333933088987011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082P06LogY ^ 2) * q11EdgeS001G027082P06LogH5)) = N3.frac (1943430798126618161119196) (17490204203111311029662337) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17490204203111311029662337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17490204203111311029662337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1943430798126618161119196 : Int) * 17490204203111311029662337 = (1943430798126618161119196 : Int) * 17490204203111311029662337 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082P06LogY ^ 2) * q11EdgeS001G027082P06LogH5)) = q11EdgeS001G027082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P06LogY ^ 2) 4 1 q11EdgeS001G027082P06LogH5 q11EdgeS001G027082P06LogH4 q11EdgeS001G027082P06LogH5_exact hBridge32
theorem q11EdgeS001G027082P06LogH3_exact : hsum (q11EdgeS001G027082P06LogY ^ 2) 3 3 = q11EdgeS001G027082P06LogH3 := by
  have hBridge1 : q11EdgeS001G027082P06LogY = N3.frac (-14977539053) (2184045716499) := rfl
  have hInt2 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14977539053 : Int) * (-14977539053 : Int) * (4770055691757630280817001 : Int) = (224326676084140136809 : Int) * 2184045716499 * 2184045716499 := rfl
  have hBridge6 : (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) = N3.frac (224326676084140136809) (4770055691757630280817001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P06LogY ^ 2) = (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) := pow_two q11EdgeS001G027082P06LogY
  have hBridge8 : (q11EdgeS001G027082P06LogY ^ 2) = N3.frac (224326676084140136809) (4770055691757630280817001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P06LogH3 = N3.frac (83432299852652340448148882281666350893401491590285) (584004736763380361838232699301483231365166632939359) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P06LogH4 = N3.frac (1943430798126618161119196) (17490204203111311029662337) := rfl
  have hInt19 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17490204203111311029662337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83429248109054337405461814185926175909309518991337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (224326676084140136809 : Int) * (1943430798126618161119196 : Int) * (83429248109054337405461814185926175909309518991337 : Int) = (435963371143291812438299391453569155996085564 : Int) * 4770055691757630280817001 * 17490204203111311029662337 := rfl
  have hBridge23 : ((q11EdgeS001G027082P06LogY ^ 2) * q11EdgeS001G027082P06LogH4) = N3.frac (435963371143291812438299391453569155996085564) (83429248109054337405461814185926175909309518991337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83429248109054337405461814185926175909309518991337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (584004736763380361838232699301483231365166632939359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83429248109054337405461814185926175909309518991337 + (435963371143291812438299391453569155996085564 : Int) * 7) * (584004736763380361838232699301483231365166632939359 : Int) = (83432299852652340448148882281666350893401491590285 : Int) * 7 * 83429248109054337405461814185926175909309518991337 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082P06LogY ^ 2) * q11EdgeS001G027082P06LogH4)) = N3.frac (83432299852652340448148882281666350893401491590285) (584004736763380361838232699301483231365166632939359) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (584004736763380361838232699301483231365166632939359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (584004736763380361838232699301483231365166632939359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83432299852652340448148882281666350893401491590285 : Int) * 584004736763380361838232699301483231365166632939359 = (83432299852652340448148882281666350893401491590285 : Int) * 584004736763380361838232699301483231365166632939359 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082P06LogY ^ 2) * q11EdgeS001G027082P06LogH4)) = q11EdgeS001G027082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P06LogY ^ 2) 3 2 q11EdgeS001G027082P06LogH4 q11EdgeS001G027082P06LogH3 q11EdgeS001G027082P06LogH4_exact hBridge32
theorem q11EdgeS001G027082P06LogH2_exact : hsum (q11EdgeS001G027082P06LogY ^ 2) 2 4 = q11EdgeS001G027082P06LogH2 := by
  have hBridge1 : q11EdgeS001G027082P06LogY = N3.frac (-14977539053) (2184045716499) := rfl
  have hInt2 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14977539053 : Int) * (-14977539053 : Int) * (4770055691757630280817001 : Int) = (224326676084140136809 : Int) * 2184045716499 * 2184045716499 := rfl
  have hBridge6 : (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) = N3.frac (224326676084140136809) (4770055691757630280817001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P06LogY ^ 2) = (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) := pow_two q11EdgeS001G027082P06LogY
  have hBridge8 : (q11EdgeS001G027082P06LogY ^ 2) = N3.frac (224326676084140136809) (4770055691757630280817001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P06LogH2 = N3.frac (2785828699064099092068800946249662800191434026321097301655247442682985745184) (13928675593057895440482998599558759430968096475861022678555726432343046211795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P06LogH3 = N3.frac (83432299852652340448148882281666350893401491590285) (584004736763380361838232699301483231365166632939359) := rfl
  have hInt19 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (584004736763380361838232699301483231365166632939359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2785735118611579088096599719911751886193619295172204535711145286468609242359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (224326676084140136809 : Int) * (83432299852652340448148882281666350893401491590285 : Int) * (2785735118611579088096599719911751886193619295172204535711145286468609242359 : Int) = (18716090504000794440245267582182799562946229778553188820431242875300565 : Int) * 4770055691757630280817001 * 584004736763380361838232699301483231365166632939359 := rfl
  have hBridge23 : ((q11EdgeS001G027082P06LogY ^ 2) * q11EdgeS001G027082P06LogH3) = N3.frac (18716090504000794440245267582182799562946229778553188820431242875300565) (2785735118611579088096599719911751886193619295172204535711145286468609242359) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2785735118611579088096599719911751886193619295172204535711145286468609242359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13928675593057895440482998599558759430968096475861022678555726432343046211795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2785735118611579088096599719911751886193619295172204535711145286468609242359 + (18716090504000794440245267582182799562946229778553188820431242875300565 : Int) * 5) * (13928675593057895440482998599558759430968096475861022678555726432343046211795 : Int) = (2785828699064099092068800946249662800191434026321097301655247442682985745184 : Int) * 5 * 2785735118611579088096599719911751886193619295172204535711145286468609242359 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082P06LogY ^ 2) * q11EdgeS001G027082P06LogH3)) = N3.frac (2785828699064099092068800946249662800191434026321097301655247442682985745184) (13928675593057895440482998599558759430968096475861022678555726432343046211795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13928675593057895440482998599558759430968096475861022678555726432343046211795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13928675593057895440482998599558759430968096475861022678555726432343046211795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2785828699064099092068800946249662800191434026321097301655247442682985745184 : Int) * 13928675593057895440482998599558759430968096475861022678555726432343046211795 = (2785828699064099092068800946249662800191434026321097301655247442682985745184 : Int) * 13928675593057895440482998599558759430968096475861022678555726432343046211795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082P06LogY ^ 2) * q11EdgeS001G027082P06LogH3)) = q11EdgeS001G027082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P06LogY ^ 2) 2 3 q11EdgeS001G027082P06LogH3 q11EdgeS001G027082P06LogH2 q11EdgeS001G027082P06LogH3_exact hBridge32
theorem q11EdgeS001G027082P06LogH1_exact : hsum (q11EdgeS001G027082P06LogY ^ 2) 1 5 = q11EdgeS001G027082P06LogH1 := by
  have hBridge1 : q11EdgeS001G027082P06LogY = N3.frac (-14977539053) (2184045716499) := rfl
  have hInt2 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14977539053 : Int) * (-14977539053 : Int) * (4770055691757630280817001 : Int) = (224326676084140136809 : Int) * 2184045716499 * 2184045716499 := rfl
  have hBridge6 : (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) = N3.frac (224326676084140136809) (4770055691757630280817001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P06LogY ^ 2) = (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) := pow_two q11EdgeS001G027082P06LogY
  have hBridge8 : (q11EdgeS001G027082P06LogY ^ 2) = N3.frac (224326676084140136809) (4770055691757630280817001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P06LogH1 = N3.frac (22147477699462667733446870945720125412981429617539949790509641502841542330906253031465295795467120121) (66440558291311400639336240525558041709582651357093020970858772171152530448790901283790886250682726795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P06LogH2 = N3.frac (2785828699064099092068800946249662800191434026321097301655247442682985745184) (13928675593057895440482998599558759430968096475861022678555726432343046211795) := rfl
  have hInt19 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13928675593057895440482998599558759430968096475861022678555726432343046211795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66440558291311400639336240525558041709582651357093020970858772171152530448790901283790886250682726795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (224326676084140136809 : Int) * (2785828699064099092068800946249662800191434026321097301655247442682985745184 : Int) * (66440558291311400639336240525558041709582651357093020970858772171152530448790901283790886250682726795 : Int) = (624935692200853668124103867444843120545831842276133556717445790698847975952603535000378572877856 : Int) * 4770055691757630280817001 * 13928675593057895440482998599558759430968096475861022678555726432343046211795 := rfl
  have hBridge23 : ((q11EdgeS001G027082P06LogY ^ 2) * q11EdgeS001G027082P06LogH2) = N3.frac (624935692200853668124103867444843120545831842276133556717445790698847975952603535000378572877856) (66440558291311400639336240525558041709582651357093020970858772171152530448790901283790886250682726795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66440558291311400639336240525558041709582651357093020970858772171152530448790901283790886250682726795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66440558291311400639336240525558041709582651357093020970858772171152530448790901283790886250682726795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66440558291311400639336240525558041709582651357093020970858772171152530448790901283790886250682726795 + (624935692200853668124103867444843120545831842276133556717445790698847975952603535000378572877856 : Int) * 3) * (66440558291311400639336240525558041709582651357093020970858772171152530448790901283790886250682726795 : Int) = (22147477699462667733446870945720125412981429617539949790509641502841542330906253031465295795467120121 : Int) * 3 * 66440558291311400639336240525558041709582651357093020970858772171152530448790901283790886250682726795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082P06LogY ^ 2) * q11EdgeS001G027082P06LogH2)) = N3.frac (22147477699462667733446870945720125412981429617539949790509641502841542330906253031465295795467120121) (66440558291311400639336240525558041709582651357093020970858772171152530448790901283790886250682726795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66440558291311400639336240525558041709582651357093020970858772171152530448790901283790886250682726795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66440558291311400639336240525558041709582651357093020970858772171152530448790901283790886250682726795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22147477699462667733446870945720125412981429617539949790509641502841542330906253031465295795467120121 : Int) * 66440558291311400639336240525558041709582651357093020970858772171152530448790901283790886250682726795 = (22147477699462667733446870945720125412981429617539949790509641502841542330906253031465295795467120121 : Int) * 66440558291311400639336240525558041709582651357093020970858772171152530448790901283790886250682726795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082P06LogY ^ 2) * q11EdgeS001G027082P06LogH2)) = q11EdgeS001G027082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P06LogY ^ 2) 1 4 q11EdgeS001G027082P06LogH2 q11EdgeS001G027082P06LogH1 q11EdgeS001G027082P06LogH2_exact hBridge32
theorem q11EdgeS001G027082P06LogH0_exact : hsum (q11EdgeS001G027082P06LogY ^ 2) 0 6 = q11EdgeS001G027082P06LogH0 := by
  have hBridge1 : q11EdgeS001G027082P06LogY = N3.frac (-14977539053) (2184045716499) := rfl
  have hInt2 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14977539053 : Int) * (-14977539053 : Int) * (4770055691757630280817001 : Int) = (224326676084140136809 : Int) * 2184045716499 * 2184045716499 := rfl
  have hBridge6 : (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) = N3.frac (224326676084140136809) (4770055691757630280817001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P06LogY ^ 2) = (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) := pow_two q11EdgeS001G027082P06LogY
  have hBridge8 : (q11EdgeS001G027082P06LogY ^ 2) = N3.frac (224326676084140136809) (4770055691757630280817001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P06LogH0 = N3.frac (316930131511080529387773796835645903066701032592995769947361040698018193082876598150539822294380432311093285599318433250875684) (316925163241024561308731453179615168364874329483074666364014732557872512523004910026995687744286257335199282695553391074241795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P06LogH1 = N3.frac (22147477699462667733446870945720125412981429617539949790509641502841542330906253031465295795467120121) (66440558291311400639336240525558041709582651357093020970858772171152530448790901283790886250682726795) := rfl
  have hInt19 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66440558291311400639336240525558041709582651357093020970858772171152530448790901283790886250682726795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (316925163241024561308731453179615168364874329483074666364014732557872512523004910026995687744286257335199282695553391074241795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (224326676084140136809 : Int) * (22147477699462667733446870945720125412981429617539949790509641502841542330906253031465295795467120121 : Int) * (316925163241024561308731453179615168364874329483074666364014732557872512523004910026995687744286257335199282695553391074241795 : Int) = (4968270055968079042343656030734701826703109921103583346308140145680559871688123544134550094174975894002903765042176633889 : Int) * 4770055691757630280817001 * 66440558291311400639336240525558041709582651357093020970858772171152530448790901283790886250682726795 := rfl
  have hBridge23 : ((q11EdgeS001G027082P06LogY ^ 2) * q11EdgeS001G027082P06LogH1) = N3.frac (4968270055968079042343656030734701826703109921103583346308140145680559871688123544134550094174975894002903765042176633889) (316925163241024561308731453179615168364874329483074666364014732557872512523004910026995687744286257335199282695553391074241795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (316925163241024561308731453179615168364874329483074666364014732557872512523004910026995687744286257335199282695553391074241795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (316925163241024561308731453179615168364874329483074666364014732557872512523004910026995687744286257335199282695553391074241795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 316925163241024561308731453179615168364874329483074666364014732557872512523004910026995687744286257335199282695553391074241795 + (4968270055968079042343656030734701826703109921103583346308140145680559871688123544134550094174975894002903765042176633889 : Int) * 1) * (316925163241024561308731453179615168364874329483074666364014732557872512523004910026995687744286257335199282695553391074241795 : Int) = (316930131511080529387773796835645903066701032592995769947361040698018193082876598150539822294380432311093285599318433250875684 : Int) * 1 * 316925163241024561308731453179615168364874329483074666364014732557872512523004910026995687744286257335199282695553391074241795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082P06LogY ^ 2) * q11EdgeS001G027082P06LogH1)) = N3.frac (316930131511080529387773796835645903066701032592995769947361040698018193082876598150539822294380432311093285599318433250875684) (316925163241024561308731453179615168364874329483074666364014732557872512523004910026995687744286257335199282695553391074241795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (316925163241024561308731453179615168364874329483074666364014732557872512523004910026995687744286257335199282695553391074241795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (316925163241024561308731453179615168364874329483074666364014732557872512523004910026995687744286257335199282695553391074241795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (316930131511080529387773796835645903066701032592995769947361040698018193082876598150539822294380432311093285599318433250875684 : Int) * 316925163241024561308731453179615168364874329483074666364014732557872512523004910026995687744286257335199282695553391074241795 = (316930131511080529387773796835645903066701032592995769947361040698018193082876598150539822294380432311093285599318433250875684 : Int) * 316925163241024561308731453179615168364874329483074666364014732557872512523004910026995687744286257335199282695553391074241795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082P06LogY ^ 2) * q11EdgeS001G027082P06LogH1)) = q11EdgeS001G027082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P06LogY ^ 2) 0 5 q11EdgeS001G027082P06LogH1 q11EdgeS001G027082P06LogH0 q11EdgeS001G027082P06LogH1_exact hBridge32
theorem q11EdgeS001G027082P06LogP0_exact : (q11EdgeS001G027082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G027082P06LogP0 := by
  have hBridge1 : q11EdgeS001G027082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G027082P06LogP1_exact : (q11EdgeS001G027082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G027082P06LogP1 := by
  have hBridge1 : q11EdgeS001G027082P06LogP1 = N3.frac (224326676084140136809) (4770055691757630280817001) := rfl
  have hBridge2 : q11EdgeS001G027082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082P06LogY = N3.frac (-14977539053) (2184045716499) := rfl
  have hInt4 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14977539053 : Int) * (-14977539053 : Int) * (4770055691757630280817001 : Int) = (224326676084140136809 : Int) * 2184045716499 * 2184045716499 := rfl
  have hBridge8 : (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) = N3.frac (224326676084140136809) (4770055691757630280817001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P06LogY ^ 2) = (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) := pow_two q11EdgeS001G027082P06LogY
  have hBridge10 : (q11EdgeS001G027082P06LogY ^ 2) = N3.frac (224326676084140136809) (4770055691757630280817001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (224326676084140136809 : Int) * (4770055691757630280817001 : Int) = (224326676084140136809 : Int) * 1 * 4770055691757630280817001 := rfl
  have hBridge15 : (q11EdgeS001G027082P06LogP0 * (q11EdgeS001G027082P06LogY ^ 2)) = N3.frac (224326676084140136809) (4770055691757630280817001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (224326676084140136809 : Int) * 4770055691757630280817001 = (224326676084140136809 : Int) * 4770055691757630280817001 := rfl
  have hBridge19 : (q11EdgeS001G027082P06LogP0 * (q11EdgeS001G027082P06LogY ^ 2)) = q11EdgeS001G027082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P06LogY ^ 2) 0 q11EdgeS001G027082P06LogP0 q11EdgeS001G027082P06LogP1 q11EdgeS001G027082P06LogP0_exact hBridge19
theorem q11EdgeS001G027082P06LogP2_exact : (q11EdgeS001G027082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G027082P06LogP2 := by
  have hBridge1 : q11EdgeS001G027082P06LogP2 = N3.frac (50322457602958730424175996390237236702481) (22753431302469364746944131141616229793448050634001) := rfl
  have hBridge2 : q11EdgeS001G027082P06LogP1 = N3.frac (224326676084140136809) (4770055691757630280817001) := rfl
  have hBridge3 : q11EdgeS001G027082P06LogY = N3.frac (-14977539053) (2184045716499) := rfl
  have hInt4 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14977539053 : Int) * (-14977539053 : Int) * (4770055691757630280817001 : Int) = (224326676084140136809 : Int) * 2184045716499 * 2184045716499 := rfl
  have hBridge8 : (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) = N3.frac (224326676084140136809) (4770055691757630280817001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P06LogY ^ 2) = (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) := pow_two q11EdgeS001G027082P06LogY
  have hBridge10 : (q11EdgeS001G027082P06LogY ^ 2) = N3.frac (224326676084140136809) (4770055691757630280817001) := hBridge9.trans hBridge8
  have hInt11 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22753431302469364746944131141616229793448050634001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (224326676084140136809 : Int) * (224326676084140136809 : Int) * (22753431302469364746944131141616229793448050634001 : Int) = (50322457602958730424175996390237236702481 : Int) * 4770055691757630280817001 * 4770055691757630280817001 := rfl
  have hBridge15 : (q11EdgeS001G027082P06LogP1 * (q11EdgeS001G027082P06LogY ^ 2)) = N3.frac (50322457602958730424175996390237236702481) (22753431302469364746944131141616229793448050634001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22753431302469364746944131141616229793448050634001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22753431302469364746944131141616229793448050634001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50322457602958730424175996390237236702481 : Int) * 22753431302469364746944131141616229793448050634001 = (50322457602958730424175996390237236702481 : Int) * 22753431302469364746944131141616229793448050634001 := rfl
  have hBridge19 : (q11EdgeS001G027082P06LogP1 * (q11EdgeS001G027082P06LogY ^ 2)) = q11EdgeS001G027082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P06LogY ^ 2) 1 q11EdgeS001G027082P06LogP1 q11EdgeS001G027082P06LogP2 q11EdgeS001G027082P06LogP1_exact hBridge19
theorem q11EdgeS001G027082P06LogP3_exact : (q11EdgeS001G027082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G027082P06LogP3 := by
  have hBridge1 : q11EdgeS001G027082P06LogP3 = N3.frac (11288669646456798228513521090281037098261214931268867369723129) (108535134491360224211555833243315008552998154357358618274460205966309451001) := rfl
  have hBridge2 : q11EdgeS001G027082P06LogP2 = N3.frac (50322457602958730424175996390237236702481) (22753431302469364746944131141616229793448050634001) := rfl
  have hBridge3 : q11EdgeS001G027082P06LogY = N3.frac (-14977539053) (2184045716499) := rfl
  have hInt4 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14977539053 : Int) * (-14977539053 : Int) * (4770055691757630280817001 : Int) = (224326676084140136809 : Int) * 2184045716499 * 2184045716499 := rfl
  have hBridge8 : (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) = N3.frac (224326676084140136809) (4770055691757630280817001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P06LogY ^ 2) = (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) := pow_two q11EdgeS001G027082P06LogY
  have hBridge10 : (q11EdgeS001G027082P06LogY ^ 2) = N3.frac (224326676084140136809) (4770055691757630280817001) := hBridge9.trans hBridge8
  have hInt11 : (22753431302469364746944131141616229793448050634001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108535134491360224211555833243315008552998154357358618274460205966309451001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50322457602958730424175996390237236702481 : Int) * (224326676084140136809 : Int) * (108535134491360224211555833243315008552998154357358618274460205966309451001 : Int) = (11288669646456798228513521090281037098261214931268867369723129 : Int) * 22753431302469364746944131141616229793448050634001 * 4770055691757630280817001 := rfl
  have hBridge15 : (q11EdgeS001G027082P06LogP2 * (q11EdgeS001G027082P06LogY ^ 2)) = N3.frac (11288669646456798228513521090281037098261214931268867369723129) (108535134491360224211555833243315008552998154357358618274460205966309451001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108535134491360224211555833243315008552998154357358618274460205966309451001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108535134491360224211555833243315008552998154357358618274460205966309451001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11288669646456798228513521090281037098261214931268867369723129 : Int) * 108535134491360224211555833243315008552998154357358618274460205966309451001 = (11288669646456798228513521090281037098261214931268867369723129 : Int) * 108535134491360224211555833243315008552998154357358618274460205966309451001 := rfl
  have hBridge19 : (q11EdgeS001G027082P06LogP2 * (q11EdgeS001G027082P06LogY ^ 2)) = q11EdgeS001G027082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P06LogY ^ 2) 2 q11EdgeS001G027082P06LogP2 q11EdgeS001G027082P06LogP3 q11EdgeS001G027082P06LogP2_exact hBridge19
theorem q11EdgeS001G027082P06LogP4_exact : (q11EdgeS001G027082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G027082P06LogP4 := by
  have hBridge1 : q11EdgeS001G027082P06LogP4 = N3.frac (2532349739201578932649607272293877467328177026959216479670368601340184058511555361) (517718636036192732254568107991361363970773906678646916656042380554435302198370659354214698057268001) := rfl
  have hBridge2 : q11EdgeS001G027082P06LogP3 = N3.frac (11288669646456798228513521090281037098261214931268867369723129) (108535134491360224211555833243315008552998154357358618274460205966309451001) := rfl
  have hBridge3 : q11EdgeS001G027082P06LogY = N3.frac (-14977539053) (2184045716499) := rfl
  have hInt4 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14977539053 : Int) * (-14977539053 : Int) * (4770055691757630280817001 : Int) = (224326676084140136809 : Int) * 2184045716499 * 2184045716499 := rfl
  have hBridge8 : (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) = N3.frac (224326676084140136809) (4770055691757630280817001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P06LogY ^ 2) = (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) := pow_two q11EdgeS001G027082P06LogY
  have hBridge10 : (q11EdgeS001G027082P06LogY ^ 2) = N3.frac (224326676084140136809) (4770055691757630280817001) := hBridge9.trans hBridge8
  have hInt11 : (108535134491360224211555833243315008552998154357358618274460205966309451001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (517718636036192732254568107991361363970773906678646916656042380554435302198370659354214698057268001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11288669646456798228513521090281037098261214931268867369723129 : Int) * (224326676084140136809 : Int) * (517718636036192732254568107991361363970773906678646916656042380554435302198370659354214698057268001 : Int) = (2532349739201578932649607272293877467328177026959216479670368601340184058511555361 : Int) * 108535134491360224211555833243315008552998154357358618274460205966309451001 * 4770055691757630280817001 := rfl
  have hBridge15 : (q11EdgeS001G027082P06LogP3 * (q11EdgeS001G027082P06LogY ^ 2)) = N3.frac (2532349739201578932649607272293877467328177026959216479670368601340184058511555361) (517718636036192732254568107991361363970773906678646916656042380554435302198370659354214698057268001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (517718636036192732254568107991361363970773906678646916656042380554435302198370659354214698057268001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (517718636036192732254568107991361363970773906678646916656042380554435302198370659354214698057268001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2532349739201578932649607272293877467328177026959216479670368601340184058511555361 : Int) * 517718636036192732254568107991361363970773906678646916656042380554435302198370659354214698057268001 = (2532349739201578932649607272293877467328177026959216479670368601340184058511555361 : Int) * 517718636036192732254568107991361363970773906678646916656042380554435302198370659354214698057268001 := rfl
  have hBridge19 : (q11EdgeS001G027082P06LogP3 * (q11EdgeS001G027082P06LogY ^ 2)) = q11EdgeS001G027082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P06LogY ^ 2) 3 q11EdgeS001G027082P06LogP3 q11EdgeS001G027082P06LogP4 q11EdgeS001G027082P06LogP3_exact hBridge19
theorem q11EdgeS001G027082P06LogP5_exact : (q11EdgeS001G027082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G027082P06LogP5 := by
  have hBridge1 : q11EdgeS001G027082P06LogP5 = N3.frac (568073599677629349417570593921062580147956718951398663197794719896324816414307789155513164981917383049) (2469546726553438140068037297503494818427592177790192205433881032918487110568869428781784579825607200014539865160156294085001) := rfl
  have hBridge2 : q11EdgeS001G027082P06LogP4 = N3.frac (2532349739201578932649607272293877467328177026959216479670368601340184058511555361) (517718636036192732254568107991361363970773906678646916656042380554435302198370659354214698057268001) := rfl
  have hBridge3 : q11EdgeS001G027082P06LogY = N3.frac (-14977539053) (2184045716499) := rfl
  have hInt4 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14977539053 : Int) * (-14977539053 : Int) * (4770055691757630280817001 : Int) = (224326676084140136809 : Int) * 2184045716499 * 2184045716499 := rfl
  have hBridge8 : (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) = N3.frac (224326676084140136809) (4770055691757630280817001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P06LogY ^ 2) = (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) := pow_two q11EdgeS001G027082P06LogY
  have hBridge10 : (q11EdgeS001G027082P06LogY ^ 2) = N3.frac (224326676084140136809) (4770055691757630280817001) := hBridge9.trans hBridge8
  have hInt11 : (517718636036192732254568107991361363970773906678646916656042380554435302198370659354214698057268001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2469546726553438140068037297503494818427592177790192205433881032918487110568869428781784579825607200014539865160156294085001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2532349739201578932649607272293877467328177026959216479670368601340184058511555361 : Int) * (224326676084140136809 : Int) * (2469546726553438140068037297503494818427592177790192205433881032918487110568869428781784579825607200014539865160156294085001 : Int) = (568073599677629349417570593921062580147956718951398663197794719896324816414307789155513164981917383049 : Int) * 517718636036192732254568107991361363970773906678646916656042380554435302198370659354214698057268001 * 4770055691757630280817001 := rfl
  have hBridge15 : (q11EdgeS001G027082P06LogP4 * (q11EdgeS001G027082P06LogY ^ 2)) = N3.frac (568073599677629349417570593921062580147956718951398663197794719896324816414307789155513164981917383049) (2469546726553438140068037297503494818427592177790192205433881032918487110568869428781784579825607200014539865160156294085001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2469546726553438140068037297503494818427592177790192205433881032918487110568869428781784579825607200014539865160156294085001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2469546726553438140068037297503494818427592177790192205433881032918487110568869428781784579825607200014539865160156294085001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (568073599677629349417570593921062580147956718951398663197794719896324816414307789155513164981917383049 : Int) * 2469546726553438140068037297503494818427592177790192205433881032918487110568869428781784579825607200014539865160156294085001 = (568073599677629349417570593921062580147956718951398663197794719896324816414307789155513164981917383049 : Int) * 2469546726553438140068037297503494818427592177790192205433881032918487110568869428781784579825607200014539865160156294085001 := rfl
  have hBridge19 : (q11EdgeS001G027082P06LogP4 * (q11EdgeS001G027082P06LogY ^ 2)) = q11EdgeS001G027082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P06LogY ^ 2) 4 q11EdgeS001G027082P06LogP4 q11EdgeS001G027082P06LogP5 q11EdgeS001G027082P06LogP4_exact hBridge19
theorem q11EdgeS001G027082P06LogP6_exact : (q11EdgeS001G027082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G027082P06LogP6 := by
  have hBridge1 : q11EdgeS001G027082P06LogP6 = N3.frac (127434062386835053909342979086445829233508308194533073460386266588055771841706509531566781579212330924180031744878117550641) (11779875419057651795577383356320117381661290359456688725048879683993241411367590710728591124566441814257035084172708907181159200097785503854019902001) := rfl
  have hBridge2 : q11EdgeS001G027082P06LogP5 = N3.frac (568073599677629349417570593921062580147956718951398663197794719896324816414307789155513164981917383049) (2469546726553438140068037297503494818427592177790192205433881032918487110568869428781784579825607200014539865160156294085001) := rfl
  have hBridge3 : q11EdgeS001G027082P06LogY = N3.frac (-14977539053) (2184045716499) := rfl
  have hInt4 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14977539053 : Int) * (-14977539053 : Int) * (4770055691757630280817001 : Int) = (224326676084140136809 : Int) * 2184045716499 * 2184045716499 := rfl
  have hBridge8 : (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) = N3.frac (224326676084140136809) (4770055691757630280817001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P06LogY ^ 2) = (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) := pow_two q11EdgeS001G027082P06LogY
  have hBridge10 : (q11EdgeS001G027082P06LogY ^ 2) = N3.frac (224326676084140136809) (4770055691757630280817001) := hBridge9.trans hBridge8
  have hInt11 : (2469546726553438140068037297503494818427592177790192205433881032918487110568869428781784579825607200014539865160156294085001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11779875419057651795577383356320117381661290359456688725048879683993241411367590710728591124566441814257035084172708907181159200097785503854019902001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (568073599677629349417570593921062580147956718951398663197794719896324816414307789155513164981917383049 : Int) * (224326676084140136809 : Int) * (11779875419057651795577383356320117381661290359456688725048879683993241411367590710728591124566441814257035084172708907181159200097785503854019902001 : Int) = (127434062386835053909342979086445829233508308194533073460386266588055771841706509531566781579212330924180031744878117550641 : Int) * 2469546726553438140068037297503494818427592177790192205433881032918487110568869428781784579825607200014539865160156294085001 * 4770055691757630280817001 := rfl
  have hBridge15 : (q11EdgeS001G027082P06LogP5 * (q11EdgeS001G027082P06LogY ^ 2)) = N3.frac (127434062386835053909342979086445829233508308194533073460386266588055771841706509531566781579212330924180031744878117550641) (11779875419057651795577383356320117381661290359456688725048879683993241411367590710728591124566441814257035084172708907181159200097785503854019902001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11779875419057651795577383356320117381661290359456688725048879683993241411367590710728591124566441814257035084172708907181159200097785503854019902001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11779875419057651795577383356320117381661290359456688725048879683993241411367590710728591124566441814257035084172708907181159200097785503854019902001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (127434062386835053909342979086445829233508308194533073460386266588055771841706509531566781579212330924180031744878117550641 : Int) * 11779875419057651795577383356320117381661290359456688725048879683993241411367590710728591124566441814257035084172708907181159200097785503854019902001 = (127434062386835053909342979086445829233508308194533073460386266588055771841706509531566781579212330924180031744878117550641 : Int) * 11779875419057651795577383356320117381661290359456688725048879683993241411367590710728591124566441814257035084172708907181159200097785503854019902001 := rfl
  have hBridge19 : (q11EdgeS001G027082P06LogP5 * (q11EdgeS001G027082P06LogY ^ 2)) = q11EdgeS001G027082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P06LogY ^ 2) 5 q11EdgeS001G027082P06LogP5 q11EdgeS001G027082P06LogP6 q11EdgeS001G027082P06LogP5_exact hBridge19
def q11EdgeS001G027082P06LogPositive : QI := ⟨((373521448899 : Rat) / 549755813888), ((93380362225 : Rat) / 137438953472)⟩
theorem q11EdgeS001G027082P06LogPositive_exact : logPos q11EdgeS001G027082P06LogArgument q11EdgeS001G027082P06LogK = q11EdgeS001G027082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G027082P06LogArgument q11EdgeS001G027082P06LogK q11EdgeS001G027082P06LogDown q11EdgeS001G027082P06LogUp q11EdgeS001G027082P06LogY q11EdgeS001G027082P06LogH0 q11EdgeS001G027082P06LogP6 q11EdgeS001G027082P06LogPositive
    q11EdgeS001G027082P06LogDown_exact q11EdgeS001G027082P06LogUp_exact q11EdgeS001G027082P06LogY_exact q11EdgeS001G027082P06LogH0_exact q11EdgeS001G027082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P06LogDown = N3.frac (1084534088723) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G027082P06LogUp = N3.frac (271133522181) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G027082P06LogY = N3.frac (-14977539053) (2184045716499) := rfl
  have hBridge7 : q11EdgeS001G027082P06LogH0 = N3.frac (316930131511080529387773796835645903066701032592995769947361040698018193082876598150539822294380432311093285599318433250875684) (316925163241024561308731453179615168364874329483074666364014732557872512523004910026995687744286257335199282695553391074241795) := rfl
  have hBridge8 : q11EdgeS001G027082P06LogP6 = N3.frac (127434062386835053909342979086445829233508308194533073460386266588055771841706509531566781579212330924180031744878117550641) (11779875419057651795577383356320117381661290359456688725048879683993241411367590710728591124566441814257035084172708907181159200097785503854019902001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1084534088723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1084534088722 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G027082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2184045716499 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2184045716498 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-14977539053 : Int) * 1 < (0 : Int) * 2184045716499 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14977539052 rfl
  have hBridge16 : q11EdgeS001G027082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G027082P06LogY) = N3.frac (14977539053) (2184045716499) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-14977539053) (2184045716499))
  have hInt18 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (316925163241024561308731453179615168364874329483074666364014732557872512523004910026995687744286257335199282695553391074241795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (692179045227306025034385539804450082132550473199954009992509931719550534596403608940404826271852951995014411787760758090051572463946875705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-14977539053 : Int) * (316930131511080529387773796835645903066701032592995769947361040698018193082876598150539822294380432311093285599318433250875684 : Int) * (692179045227306025034385539804450082132550473199954009992509931719550534596403608940404826271852951995014411787760758090051572463946875705 : Int) = (-4746833421779634531133296222835974335660967179537019998650403741345289866603278714379497761445762987378422730189874344197764303558087252 : Int) * 2184045716499 * 316925163241024561308731453179615168364874329483074666364014732557872512523004910026995687744286257335199282695553391074241795 := rfl
  have hBridge22 : (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogH0) = N3.frac (-4746833421779634531133296222835974335660967179537019998650403741345289866603278714379497761445762987378422730189874344197764303558087252) (692179045227306025034385539804450082132550473199954009992509931719550534596403608940404826271852951995014411787760758090051572463946875705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (692179045227306025034385539804450082132550473199954009992509931719550534596403608940404826271852951995014411787760758090051572463946875705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (692179045227306025034385539804450082132550473199954009992509931719550534596403608940404826271852951995014411787760758090051572463946875705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4746833421779634531133296222835974335660967179537019998650403741345289866603278714379497761445762987378422730189874344197764303558087252 : Int) * (692179045227306025034385539804450082132550473199954009992509931719550534596403608940404826271852951995014411787760758090051572463946875705 : Int) = (-9493666843559269062266592445671948671321934359074039997300807482690579733206557428758995522891525974756845460379748688395528607116174504 : Int) * 1 * 692179045227306025034385539804450082132550473199954009992509931719550534596403608940404826271852951995014411787760758090051572463946875705 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogH0)) = N3.frac (-9493666843559269062266592445671948671321934359074039997300807482690579733206557428758995522891525974756845460379748688395528607116174504) (692179045227306025034385539804450082132550473199954009992509931719550534596403608940404826271852951995014411787760758090051572463946875705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11779875419057651795577383356320117381661290359456688725048879683993241411367590710728591124566441814257035084172708907181159200097785503854019902001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25727786449884726995260260111853768186838216746052464986857395238224263639763807657280602448978526572949999663763364799846234131570953651628068622767179808814499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14977539053 : Int) * (127434062386835053909342979086445829233508308194533073460386266588055771841706509531566781579212330924180031744878117550641 : Int) * (25727786449884726995260260111853768186838216746052464986857395238224263639763807657280602448978526572949999663763364799846234131570953651628068622767179808814499 : Int) = (1908648646081260412996544790838604670313839742183579028853053156287474386101216980673358207380173699396066007461691738339850282682973 : Int) * 2184045716499 * 11779875419057651795577383356320117381661290359456688725048879683993241411367590710728591124566441814257035084172708907181159200097785503854019902001 := rfl
  have hBridge32 : ((-q11EdgeS001G027082P06LogY) * q11EdgeS001G027082P06LogP6) = N3.frac (1908648646081260412996544790838604670313839742183579028853053156287474386101216980673358207380173699396066007461691738339850282682973) (25727786449884726995260260111853768186838216746052464986857395238224263639763807657280602448978526572949999663763364799846234131570953651628068622767179808814499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2184045716499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-14977539053 : Int) * (-14977539053 : Int) * (4770055691757630280817001 : Int) = (224326676084140136809 : Int) * 2184045716499 * 2184045716499 := rfl
  have hBridge37 : (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) = N3.frac (224326676084140136809) (4770055691757630280817001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G027082P06LogY ^ 2) = (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogY) := pow_two q11EdgeS001G027082P06LogY
  have hBridge39 : (q11EdgeS001G027082P06LogY ^ 2) = N3.frac (224326676084140136809) (4770055691757630280817001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4770055691757630280817001 - (224326676084140136809 : Int) * 1) * (4770055691757630280817001 : Int) = (4769831365081546140680192 : Int) * 1 * 4770055691757630280817001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G027082P06LogY ^ 2)) = N3.frac (4769831365081546140680192) (4770055691757630280817001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25727786449884726995260260111853768186838216746052464986857395238224263639763807657280602448978526572949999663763364799846234131570953651628068622767179808814499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4770055691757630280817001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25726576520862875551640058929869645840174467760722027452963616284798604587755806032965675679752337877552398208674726608076577012892692336106122104269086872567808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4769831365081546140680192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1908648646081260412996544790838604670313839742183579028853053156287474386101216980673358207380173699396066007461691738339850282682973 : Int) * 4770055691757630280817001 * (25726576520862875551640058929869645840174467760722027452963616284798604587755806032965675679752337877552398208674726608076577012892692336106122104269086872567808 : Int) = (1908648646081260412996544790838604670313839742183579028853053156287474386101216980673358207380173699396066007461691738339850282682973 : Int) * 25727786449884726995260260111853768186838216746052464986857395238224263639763807657280602448978526572949999663763364799846234131570953651628068622767179808814499 * (4769831365081546140680192 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G027082P06LogY) * q11EdgeS001G027082P06LogP6) / ((1 : Rat) - (q11EdgeS001G027082P06LogY ^ 2))) = N3.frac (1908648646081260412996544790838604670313839742183579028853053156287474386101216980673358207380173699396066007461691738339850282682973) (25726576520862875551640058929869645840174467760722027452963616284798604587755806032965675679752337877552398208674726608076577012892692336106122104269086872567808) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25726576520862875551640058929869645840174467760722027452963616284798604587755806032965675679752337877552398208674726608076577012892692336106122104269086872567808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12863288260431437775820029464934822920087233880361013726481808142399302293877903016482837839876168938776199104337363304038288506446346168053061052134543436283904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1908648646081260412996544790838604670313839742183579028853053156287474386101216980673358207380173699396066007461691738339850282682973 : Int) * (12863288260431437775820029464934822920087233880361013726481808142399302293877903016482837839876168938776199104337363304038288506446346168053061052134543436283904 : Int) = (1908648646081260412996544790838604670313839742183579028853053156287474386101216980673358207380173699396066007461691738339850282682973 : Int) * 1 * 25726576520862875551640058929869645840174467760722027452963616284798604587755806032965675679752337877552398208674726608076577012892692336106122104269086872567808 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G027082P06LogY) * q11EdgeS001G027082P06LogP6) / ((1 : Rat) - (q11EdgeS001G027082P06LogY ^ 2)))) = N3.frac (1908648646081260412996544790838604670313839742183579028853053156287474386101216980673358207380173699396066007461691738339850282682973) (12863288260431437775820029464934822920087233880361013726481808142399302293877903016482837839876168938776199104337363304038288506446346168053061052134543436283904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G027082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G027082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G027082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G027082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((271133522181 : Int) * 1099511627776 - (1084534088723 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G027082P06LogUp - q11EdgeS001G027082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1084534088723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1084534088723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1084534088723 : Int) = (1 : Int) * 1099511627776 * (1084534088723 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G027082P06LogUp - q11EdgeS001G027082P06LogDown) / q11EdgeS001G027082P06LogDown) = N3.frac (1) (1084534088723) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (692179045227306025034385539804450082132550473199954009992509931719550534596403608940404826271852951995014411787760758090051572463946875705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12863288260431437775820029464934822920087233880361013726481808142399302293877903016482837839876168938776199104337363304038288506446346168053061052134543436283904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4952365980266103543690711343999906824233585043938990284695496134823731383142992661345892568352325041428836655169884872054741074981843274700428505071799222969303040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9493666843559269062266592445671948671321934359074039997300807482690579733206557428758995522891525974756845460379748688395528607116174504 : Int) * 12863288260431437775820029464934822920087233880361013726481808142399302293877903016482837839876168938776199104337363304038288506446346168053061052134543436283904 - (1908648646081260412996544790838604670313839742183579028853053156287474386101216980673358207380173699396066007461691738339850282682973 : Int) * 692179045227306025034385539804450082132550473199954009992509931719550534596403608940404826271852951995014411787760758090051572463946875705) * (4952365980266103543690711343999906824233585043938990284695496134823731383142992661345892568352325041428836655169884872054741074981843274700428505071799222969303040 : Int) = (-67924784820065582552503634429742197561345834535089926809887165044303804467311727231785323063490786458256923544295381530995229582094660151280644135891128125281757 : Int) * 692179045227306025034385539804450082132550473199954009992509931719550534596403608940404826271852951995014411787760758090051572463946875705 * 12863288260431437775820029464934822920087233880361013726481808142399302293877903016482837839876168938776199104337363304038288506446346168053061052134543436283904 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082P06LogY) * q11EdgeS001G027082P06LogP6) / ((1 : Rat) - (q11EdgeS001G027082P06LogY ^ 2))))) = N3.frac (-67924784820065582552503634429742197561345834535089926809887165044303804467311727231785323063490786458256923544295381530995229582094660151280644135891128125281757) (4952365980266103543690711343999906824233585043938990284695496134823731383142992661345892568352325041428836655169884872054741074981843274700428505071799222969303040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G027082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4952365980266103543690711343999906824233585043938990284695496134823731383142992661345892568352325041428836655169884872054741074981843274700428505071799222969303040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (472294424082384447449751982116690332816465858835124042958783734781621111215876833090390450320465568678744950787533271031831843851265265913050508982829973504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-67924784820065582552503634429742197561345834535089926809887165044303804467311727231785323063490786458256923544295381530995229582094660151280644135891128125281757 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4952365980266103543690711343999906824233585043938990284695496134823731383142992661345892568352325041428836655169884872054741074981843274700428505071799222969303040) * (472294424082384447449751982116690332816465858835124042958783734781621111215876833090390450320465568678744950787533271031831843851265265913050508982829973504000000000000000000000 : Int) = (320891736173856147719483145773568981130960374171833218802051028723148527495952128489428665064388911466561111627728464424501597362012672872716345696961800389957164902484299109043 : Int) * 4952365980266103543690711343999906824233585043938990284695496134823731383142992661345892568352325041428836655169884872054741074981843274700428505071799222969303040 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082P06LogY) * q11EdgeS001G027082P06LogP6) / ((1 : Rat) - (q11EdgeS001G027082P06LogY ^ 2))))) + ((q11EdgeS001G027082P06LogK : Rat) * L2.lo)) = N3.frac (320891736173856147719483145773568981130960374171833218802051028723148527495952128489428665064388911466561111627728464424501597362012672872716345696961800389957164902484299109043) (472294424082384447449751982116690332816465858835124042958783734781621111215876833090390450320465568678744950787533271031831843851265265913050508982829973504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (692179045227306025034385539804450082132550473199954009992509931719550534596403608940404826271852951995014411787760758090051572463946875705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12863288260431437775820029464934822920087233880361013726481808142399302293877903016482837839876168938776199104337363304038288506446346168053061052134543436283904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4952365980266103543690711343999906824233585043938990284695496134823731383142992661345892568352325041428836655169884872054741074981843274700428505071799222969303040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9493666843559269062266592445671948671321934359074039997300807482690579733206557428758995522891525974756845460379748688395528607116174504 : Int) * 12863288260431437775820029464934822920087233880361013726481808142399302293877903016482837839876168938776199104337363304038288506446346168053061052134543436283904 + (1908648646081260412996544790838604670313839742183579028853053156287474386101216980673358207380173699396066007461691738339850282682973 : Int) * 692179045227306025034385539804450082132550473199954009992509931719550534596403608940404826271852951995014411787760758090051572463946875705) * (4952365980266103543690711343999906824233585043938990284695496134823731383142992661345892568352325041428836655169884872054741074981843274700428505071799222969303040 : Int) = (-67924784820065582552503632960082740078775316527750437864161568902647202985955875014934392722135509160319848425809561848261481047123834405778005614206410459392547 : Int) * 692179045227306025034385539804450082132550473199954009992509931719550534596403608940404826271852951995014411787760758090051572463946875705 * 12863288260431437775820029464934822920087233880361013726481808142399302293877903016482837839876168938776199104337363304038288506446346168053061052134543436283904 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P06LogY) * q11EdgeS001G027082P06LogP6) / ((1 : Rat) - (q11EdgeS001G027082P06LogY ^ 2))))) = N3.frac (-67924784820065582552503632960082740078775316527750437864161568902647202985955875014934392722135509160319848425809561848261481047123834405778005614206410459392547) (4952365980266103543690711343999906824233585043938990284695496134823731383142992661345892568352325041428836655169884872054741074981843274700428505071799222969303040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4952365980266103543690711343999906824233585043938990284695496134823731383142992661345892568352325041428836655169884872054741074981843274700428505071799222969303040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1084534088723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4952365980266103543690711343999906824233585043938990284695496134823731383142992661345892568352325041428836655169884872054741074981843274700428505071799222969303040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-67924784820065582552503632960082740078775316527750437864161568902647202985955875014934392722135509160319848425809561848261481047123834405778005614206410459392547 : Int) * 1084534088723 + (1 : Int) * 4952365980266103543690711343999906824233585043938990284695496134823731383142992661345892568352325041428836655169884872054741074981843274700428505071799222969303040) * (4952365980266103543690711343999906824233585043938990284695496134823731383142992661345892568352325041428836655169884872054741074981843274700428505071799222969303040 : Int) = (-67924784815499229100121756331029643371321232424545853079066205920315983998399017276831296310566236417656419253371067353013441086953944214388269723926445873900067 : Int) * 4952365980266103543690711343999906824233585043938990284695496134823731383142992661345892568352325041428836655169884872054741074981843274700428505071799222969303040 * 1084534088723 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P06LogY) * q11EdgeS001G027082P06LogP6) / ((1 : Rat) - (q11EdgeS001G027082P06LogY ^ 2))))) + ((q11EdgeS001G027082P06LogUp - q11EdgeS001G027082P06LogDown) / q11EdgeS001G027082P06LogDown)) = N3.frac (-67924784815499229100121756331029643371321232424545853079066205920315983998399017276831296310566236417656419253371067353013441086953944214388269723926445873900067) (4952365980266103543690711343999906824233585043938990284695496134823731383142992661345892568352325041428836655169884872054741074981843274700428505071799222969303040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G027082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4952365980266103543690711343999906824233585043938990284695496134823731383142992661345892568352325041428836655169884872054741074981843274700428505071799222969303040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (472294424082384447449751982116690332816465858835124042958783734781621111215876833090390450320465568678744950787533271031831843851265265913050508982829973504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-67924784815499229100121756331029643371321232424545853079066205920315983998399017276831296310566236417656419253371067353013441086953944214388269723926445873900067 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4952365980266103543690711343999906824233585043938990284695496134823731383142992661345892568352325041428836655169884872054741074981843274700428505071799222969303040) * (472294424082384447449751982116690332816465858835124042958783734781621111215876833090390450320465568678744950787533271031831843851265265913050508982829973504000000000000000000000 : Int) = (320891736174291629120672400923312886935948788312014186185917772208401557391125030223759582245028897762446807739338556513144731016636715460849882559043950422580657954496914238797 : Int) * 4952365980266103543690711343999906824233585043938990284695496134823731383142992661345892568352325041428836655169884872054741074981843274700428505071799222969303040 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P06LogY) * q11EdgeS001G027082P06LogP6) / ((1 : Rat) - (q11EdgeS001G027082P06LogY ^ 2))))) + ((q11EdgeS001G027082P06LogUp - q11EdgeS001G027082P06LogDown) / q11EdgeS001G027082P06LogDown)) + ((q11EdgeS001G027082P06LogK : Rat) * L2.hi)) = N3.frac (320891736174291629120672400923312886935948788312014186185917772208401557391125030223759582245028897762446807739338556513144731016636715460849882559043950422580657954496914238797) (472294424082384447449751982116690332816465858835124042958783734781621111215876833090390450320465568678744950787533271031831843851265265913050508982829973504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (472294424082384447449751982116690332816465858835124042958783734781621111215876833090390450320465568678744950787533271031831843851265265913050508982829973504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (747042897798 : Int) * 472294424082384447449751982116690332816465858835124042958783734781621111215876833090390450320465568678744950787533271031831843851265265913050508982829973504000000000000000000000 ≤ (320891736173856147719483145773568981130960374171833218802051028723148527495952128489428665064388911466561111627728464424501597362012672872716345696961800389957164902484299109043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41320405563852122047305152098360362502504578321456209953050684090349509083157858514199727069745072704007852755268242116048741350662779516669531293674000652568019666335451578368 rfl
  have hInt115 : (320891736173856147719483145773568981130960374171833218802051028723148527495952128489428665064388911466561111627728464424501597362012672872716345696961800389957164902484299109043 : Int) * 1099511627776 < ((747042897798 : Int)+1) * 472294424082384447449751982116690332816465858835124042958783734781621111215876833090390450320465568678744950787533271031831843851265265913050508982829973504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 430974018518532325402446830018329970313961280513667833005733050691271602132718974576190723250720495974737098032265028915783102500602486396380977689155972851431980333664548421631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082P06LogY) * q11EdgeS001G027082P06LogP6) / ((1 : Rat) - (q11EdgeS001G027082P06LogY ^ 2))))) + ((q11EdgeS001G027082P06LogK : Rat) * L2.lo))) = N3.frac (747042897798) 1099511627776 := root129_rdn_cert (747042897798 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (472294424082384447449751982116690332816465858835124042958783734781621111215876833090390450320465568678744950787533271031831843851265265913050508982829973504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((747042897800 : Int)-1) * 472294424082384447449751982116690332816465858835124042958783734781621111215876833090390450320465568678744950787533271031831843851265265913050508982829973504000000000000000000000 < (320891736174291629120672400923312886935948788312014186185917772208401557391125030223759582245028897762446807739338556513144731016636715460849882559043950422580657954496914238797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47842845769238906533465671160496881777229614936019537537069300586276228746761276952325242372894007336549026581006538845425752883650570487663017314552376505984713868761442025471 rfl
  have hInt119 : (320891736174291629120672400923312886935948788312014186185917772208401557391125030223759582245028897762446807739338556513144731016636715460849882559043950422580657954496914238797 : Int) * 1099511627776 ≤ (747042897800 : Int) * 472294424082384447449751982116690332816465858835124042958783734781621111215876833090390450320465568678744950787533271031831843851265265913050508982829973504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 424451578313145540916286310956193451039236243899104505421714434195344882469115556138065207947571561342195924206526732186406090967614695425387491668277596998015286131238557974528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P06LogY) * q11EdgeS001G027082P06LogP6) / ((1 : Rat) - (q11EdgeS001G027082P06LogY ^ 2))))) + ((q11EdgeS001G027082P06LogUp - q11EdgeS001G027082P06LogDown) / q11EdgeS001G027082P06LogDown)) + ((q11EdgeS001G027082P06LogK : Rat) * L2.hi))) = N3.frac (747042897800) 1099511627776 := root129_rup_cert (747042897800 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G027082P06LogPositive.lo = N3.frac (373521448899) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G027082P06LogPositive.hi = N3.frac (93380362225) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (747042897798 : Int) * 549755813888 = (373521448899 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082P06LogY) * q11EdgeS001G027082P06LogP6) / ((1 : Rat) - (q11EdgeS001G027082P06LogY ^ 2))))) + ((q11EdgeS001G027082P06LogK : Rat) * L2.lo))) = q11EdgeS001G027082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (747042897800 : Int) * 137438953472 = (93380362225 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G027082P06LogY * q11EdgeS001G027082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P06LogY) * q11EdgeS001G027082P06LogP6) / ((1 : Rat) - (q11EdgeS001G027082P06LogY ^ 2))))) + ((q11EdgeS001G027082P06LogUp - q11EdgeS001G027082P06LogDown) / q11EdgeS001G027082P06LogDown)) + ((q11EdgeS001G027082P06LogK : Rat) * L2.hi))) = q11EdgeS001G027082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G027082P06LogValue : QI := ⟨((373521448899 : Rat) / 549755813888), ((93380362225 : Rat) / 137438953472)⟩
theorem q11EdgeS001G027082P06LogValue_exact : logI q11EdgeS001G027082P06LogArgument = q11EdgeS001G027082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G027082P06LogArgument q11EdgeS001G027082P06LogK q11EdgeS001G027082P06LogPositive q11EdgeS001G027082P06LogValue q11EdgeS001G027082P06LogK_exact q11EdgeS001G027082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P06LogArgument = N3.frac (193687931333658353571807307151552351389441) (98181391841682553141533422393886025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98181391841682553141533422393886025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98181391841682553141533422393886024999999 rfl
  have hInt7 : (0 : Int) * 98181391841682553141533422393886025000000 < (193687931333658353571807307151552351389441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193687931333658353571807307151552351389440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G027082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082P06LogPositive.lo = N3.frac (373521448899) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G027082P06LogPositive.hi = N3.frac (93380362225) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G027082P06LogValue.lo = N3.frac (373521448899) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G027082P06LogValue.hi = N3.frac (93380362225) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (373521448899 : Int) * 549755813888 = (373521448899 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G027082P06LogPositive.lo = q11EdgeS001G027082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (93380362225 : Int) * 137438953472 = (93380362225 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G027082P06LogPositive.hi = q11EdgeS001G027082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G027082P06AtanMagnitude : Rat := ((438534866715879801729 : Rat) / 37082367887500000000)
def q11EdgeS001G027082P06AtanReduced : Rat := ((37082367887500000000 : Rat) / 438534866715879801729)
def q11EdgeS001G027082P06AtanRatio : Rat := ((37082367887500000000 : Rat) / 438534866715879801729)
def q11EdgeS001G027082P06AtanDown : Rat := ((92974351123 : Rat) / 1099511627776)
def q11EdgeS001G027082P06AtanUp : Rat := ((23243587781 : Rat) / 274877906944)
def q11EdgeS001G027082P06AtanIndex : Nat := 0
theorem q11EdgeS001G027082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G027082P06AtanArgument = q11EdgeS001G027082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G027082P06AtanArgument = N3.frac (438534866715879801729) (37082367887500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt5 : (0 : Int) * 37082367887500000000 ≤ (438534866715879801729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 438534866715879801729 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G027082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G027082P06AtanMagnitude = N3.frac (438534866715879801729) (37082367887500000000) := rfl
  have hInt8 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (438534866715879801729 : Int) * 37082367887500000000 = (438534866715879801729 : Int) * 37082367887500000000 := rfl
  have hBridge11 : q11EdgeS001G027082P06AtanArgument = q11EdgeS001G027082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G027082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G027082P06AtanMagnitude = q11EdgeS001G027082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G027082P06AtanMagnitude = N3.frac (438534866715879801729) (37082367887500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt5 : (1 : Int) * 37082367887500000000 < (438534866715879801729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401452498828379801728 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G027082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (438534866715879801729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (438534866715879801729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 37082367887500000000 * (438534866715879801729 : Int) = (37082367887500000000 : Int) * 1 * (438534866715879801729 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G027082P06AtanMagnitude) = N3.frac (37082367887500000000) (438534866715879801729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G027082P06AtanReduced = N3.frac (37082367887500000000) (438534866715879801729) := rfl
  have hInt14 : (438534866715879801729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (438534866715879801729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (37082367887500000000 : Int) * 438534866715879801729 = (37082367887500000000 : Int) * 438534866715879801729 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G027082P06AtanMagnitude) = q11EdgeS001G027082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G027082P06AtanIndex_exact : atIdx q11EdgeS001G027082P06AtanReduced = q11EdgeS001G027082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G027082P06AtanReduced = N3.frac (37082367887500000000) (438534866715879801729) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (438534866715879801729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 438534866715879801728 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (37082367887500000000 : Int) * 8 < (1 : Int) * 438534866715879801729 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141875923615879801728 rfl
  have hBridge13 : q11EdgeS001G027082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G027082P06AtanIndex]
theorem q11EdgeS001G027082P06AtanRatio_exact : (q11EdgeS001G027082P06AtanReduced - (q11EdgeS001G027082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G027082P06AtanReduced * ((q11EdgeS001G027082P06AtanIndex : Rat) / 4)) = q11EdgeS001G027082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G027082P06AtanReduced = N3.frac (37082367887500000000) (438534866715879801729) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G027082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G027082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G027082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G027082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (438534866715879801729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (438534866715879801729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((37082367887500000000 : Int) * 1 - (0 : Int) * 438534866715879801729) * (438534866715879801729 : Int) = (37082367887500000000 : Int) * 438534866715879801729 * 1 := rfl
  have hBridge16 : (q11EdgeS001G027082P06AtanReduced - ((q11EdgeS001G027082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (37082367887500000000) (438534866715879801729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (438534866715879801729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37082367887500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 438534866715879801729 * 1 := rfl
  have hBridge22 : (q11EdgeS001G027082P06AtanReduced * ((q11EdgeS001G027082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G027082P06AtanReduced * ((q11EdgeS001G027082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (438534866715879801729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (438534866715879801729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (37082367887500000000 : Int) * 1 * (438534866715879801729 : Int) = (37082367887500000000 : Int) * 438534866715879801729 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082P06AtanReduced - ((q11EdgeS001G027082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082P06AtanReduced * ((q11EdgeS001G027082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (37082367887500000000) (438534866715879801729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G027082P06AtanRatio = N3.frac (37082367887500000000) (438534866715879801729) := rfl
  have hInt35 : (438534866715879801729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (438534866715879801729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (37082367887500000000 : Int) * 438534866715879801729 = (37082367887500000000 : Int) * 438534866715879801729 := rfl
  have hBridge38 : ((q11EdgeS001G027082P06AtanReduced - ((q11EdgeS001G027082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082P06AtanReduced * ((q11EdgeS001G027082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G027082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G027082P06AtanDown_exact : rdn q11EdgeS001G027082P06AtanRatio = q11EdgeS001G027082P06AtanDown := by
  have hBridge1 : q11EdgeS001G027082P06AtanRatio = N3.frac (37082367887500000000) (438534866715879801729) := rfl
  have hInt2 : 0 < (438534866715879801729 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (92974351123 : Int) * 438534866715879801729 ≤ (37082367887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53380877384331508333 rfl
  have hInt4 : (37082367887500000000 : Int) * 1099511627776 < ((92974351123 : Int)+1) * 438534866715879801729 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 385153989331548293395 rfl
  have hBridge5 : (rdn q11EdgeS001G027082P06AtanRatio) = N3.frac (92974351123) 1099511627776 := root129_rdn_cert (92974351123 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082P06AtanDown = N3.frac (92974351123) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92974351123 : Int) * 1099511627776 = (92974351123 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G027082P06AtanRatio) = q11EdgeS001G027082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G027082P06AtanUp_exact : rup q11EdgeS001G027082P06AtanRatio = q11EdgeS001G027082P06AtanUp := by
  have hBridge1 : q11EdgeS001G027082P06AtanRatio = N3.frac (37082367887500000000) (438534866715879801729) := rfl
  have hInt2 : 0 < (438534866715879801729 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((92974351124 : Int)-1) * 438534866715879801729 < (37082367887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53380877384331508332 rfl
  have hInt4 : (37082367887500000000 : Int) * 1099511627776 ≤ (92974351124 : Int) * 438534866715879801729 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 385153989331548293396 rfl
  have hBridge5 : (rup q11EdgeS001G027082P06AtanRatio) = N3.frac (92974351124) 1099511627776 := root129_rup_cert (92974351124 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082P06AtanUp = N3.frac (23243587781) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92974351124 : Int) * 274877906944 = (23243587781 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G027082P06AtanRatio) = q11EdgeS001G027082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G027082P06AtanH0 : Rat := ((8926260977793574801858522567597952525882509819175112655516941487703787930599173239155695714321501474477874141518119474937453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G027082P06AtanH1 : Rat := ((2456534573844136319454072816395148429713384450013491610048796897654528140508525582429284350903663003 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G027082P06AtanH2 : Rat := ((1218205980755814498075105793411537214464835877636381721359595128548225984413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G027082P06AtanH3 : Rat := ((143888701701191505733478088859722829797028964778799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G027082P06AtanH4 : Rat := ((13220385946060234899517775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G027082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082P06AtanP1 : Rat := ((8644229966742891361129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G027082P06AtanP2 : Rat := ((74722711717935808687259546357668098292154641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G027082P06AtanP3 : Rat := ((645920303828470914134239303882448316213823698244851927554644349689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G027082P06AtanP4 : Rat := ((5583483646481741413610594324379611797546019959654172324395472406832365622039970257838881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G027082P06AtanP5 : Rat := ((48264916655736341365372232844675147643807442956052296553311305156060552277102798688847861806596649388068256649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G027082P06AtanP6 : Rat := ((417213038897864177454913723242942299163797232807490031494854814471584723303690847533284555542223117725839064793657356047933714396721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G027082P06AtanH6_exact : hsum (-q11EdgeS001G027082P06AtanDown ^ 2) 6 0 = q11EdgeS001G027082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G027082P06AtanDown = N3.frac (92974351123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92974351123 : Int) * (92974351123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8644229966742891361129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanDown) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P06AtanDown ^ 2) = (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanDown) := pow_two q11EdgeS001G027082P06AtanDown
  have hBridge8 : (q11EdgeS001G027082P06AtanDown ^ 2) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P06AtanDown ^ 2)) = N3.frac (-8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G027082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G027082P06AtanH5_exact : hsum (-q11EdgeS001G027082P06AtanDown ^ 2) 5 1 = q11EdgeS001G027082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G027082P06AtanDown = N3.frac (92974351123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92974351123 : Int) * (92974351123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8644229966742891361129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanDown) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P06AtanDown ^ 2) = (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanDown) := pow_two q11EdgeS001G027082P06AtanDown
  have hBridge8 : (q11EdgeS001G027082P06AtanDown ^ 2) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P06AtanDown ^ 2)) = N3.frac (-8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8644229966742891361129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P06AtanDown ^ 2)) * q11EdgeS001G027082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082P06AtanDown ^ 2)) * q11EdgeS001G027082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082P06AtanDown ^ 2)) * q11EdgeS001G027082P06AtanH6)) = q11EdgeS001G027082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P06AtanDown ^ 2) 5 0 q11EdgeS001G027082P06AtanH6 q11EdgeS001G027082P06AtanH5 q11EdgeS001G027082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_20f9ef3b70e823e3 : q11EdgeS001G027082P06AtanH4 = N3.frac (13220385946060234899517775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G027082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P06AtanH4_exact : hsum (-q11EdgeS001G027082P06AtanDown ^ 2) 4 2 = q11EdgeS001G027082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G027082P06AtanDown = N3.frac (92974351123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92974351123 : Int) * (92974351123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8644229966742891361129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanDown) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P06AtanDown ^ 2) = (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanDown) := pow_two q11EdgeS001G027082P06AtanDown
  have hBridge8 : (q11EdgeS001G027082P06AtanDown ^ 2) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P06AtanDown ^ 2)) = N3.frac (-8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P06AtanH4 = N3.frac (13220385946060234899517775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_20f9ef3b70e823e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8644229966742891361129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8644229966742891361129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P06AtanDown ^ 2)) * q11EdgeS001G027082P06AtanH5) = N3.frac (-8644229966742891361129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8644229966742891361129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13220385946060234899517775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082P06AtanDown ^ 2)) * q11EdgeS001G027082P06AtanH5)) = N3.frac (13220385946060234899517775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13220385946060234899517775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13220385946060234899517775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082P06AtanDown ^ 2)) * q11EdgeS001G027082P06AtanH5)) = q11EdgeS001G027082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P06AtanDown ^ 2) 4 1 q11EdgeS001G027082P06AtanH5 q11EdgeS001G027082P06AtanH4 q11EdgeS001G027082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d53d6abe532539cf : q11EdgeS001G027082P06AtanH3 = N3.frac (143888701701191505733478088859722829797028964778799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G027082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P06AtanH3_exact : hsum (-q11EdgeS001G027082P06AtanDown ^ 2) 3 3 = q11EdgeS001G027082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G027082P06AtanDown = N3.frac (92974351123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92974351123 : Int) * (92974351123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8644229966742891361129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanDown) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P06AtanDown ^ 2) = (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanDown) := pow_two q11EdgeS001G027082P06AtanDown
  have hBridge8 : (q11EdgeS001G027082P06AtanDown ^ 2) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P06AtanDown ^ 2)) = N3.frac (-8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P06AtanH3 = N3.frac (143888701701191505733478088859722829797028964778799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d53d6abe532539cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P06AtanH4 = N3.frac (13220385946060234899517775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_20f9ef3b70e823e3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8644229966742891361129 : Int) * (13220385946060234899517775 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-114280056366840452669529939884169878415479567975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P06AtanDown ^ 2)) * q11EdgeS001G027082P06AtanH4) = N3.frac (-114280056366840452669529939884169878415479567975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-114280056366840452669529939884169878415479567975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143888701701191505733478088859722829797028964778799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082P06AtanDown ^ 2)) * q11EdgeS001G027082P06AtanH4)) = N3.frac (143888701701191505733478088859722829797028964778799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143888701701191505733478088859722829797028964778799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143888701701191505733478088859722829797028964778799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082P06AtanDown ^ 2)) * q11EdgeS001G027082P06AtanH4)) = q11EdgeS001G027082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P06AtanDown ^ 2) 3 2 q11EdgeS001G027082P06AtanH4 q11EdgeS001G027082P06AtanH3 q11EdgeS001G027082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f734ff9b537a93f0 : q11EdgeS001G027082P06AtanH2 = N3.frac (1218205980755814498075105793411537214464835877636381721359595128548225984413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G027082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P06AtanH2_exact : hsum (-q11EdgeS001G027082P06AtanDown ^ 2) 2 4 = q11EdgeS001G027082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G027082P06AtanDown = N3.frac (92974351123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92974351123 : Int) * (92974351123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8644229966742891361129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanDown) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P06AtanDown ^ 2) = (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanDown) := pow_two q11EdgeS001G027082P06AtanDown
  have hBridge8 : (q11EdgeS001G027082P06AtanDown ^ 2) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P06AtanDown ^ 2)) = N3.frac (-8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P06AtanH2 = N3.frac (1218205980755814498075105793411537214464835877636381721359595128548225984413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f734ff9b537a93f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P06AtanH3 = N3.frac (143888701701191505733478088859722829797028964778799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d53d6abe532539cf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8644229966742891361129 : Int) * (143888701701191505733478088859722829797028964778799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1243807027121168465223874920661063400722092579684443323735593789511904071 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P06AtanDown ^ 2)) * q11EdgeS001G027082P06AtanH3) = N3.frac (-1243807027121168465223874920661063400722092579684443323735593789511904071) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1243807027121168465223874920661063400722092579684443323735593789511904071 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218205980755814498075105793411537214464835877636381721359595128548225984413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082P06AtanDown ^ 2)) * q11EdgeS001G027082P06AtanH3)) = N3.frac (1218205980755814498075105793411537214464835877636381721359595128548225984413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218205980755814498075105793411537214464835877636381721359595128548225984413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218205980755814498075105793411537214464835877636381721359595128548225984413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082P06AtanDown ^ 2)) * q11EdgeS001G027082P06AtanH3)) = q11EdgeS001G027082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P06AtanDown ^ 2) 2 3 q11EdgeS001G027082P06AtanH3 q11EdgeS001G027082P06AtanH2 q11EdgeS001G027082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cd173cd78490f7bf : q11EdgeS001G027082P06AtanH1 = N3.frac (2456534573844136319454072816395148429713384450013491610048796897654528140508525582429284350903663003) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G027082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P06AtanH1_exact : hsum (-q11EdgeS001G027082P06AtanDown ^ 2) 1 5 = q11EdgeS001G027082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G027082P06AtanDown = N3.frac (92974351123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92974351123 : Int) * (92974351123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8644229966742891361129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanDown) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P06AtanDown ^ 2) = (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanDown) := pow_two q11EdgeS001G027082P06AtanDown
  have hBridge8 : (q11EdgeS001G027082P06AtanDown ^ 2) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P06AtanDown ^ 2)) = N3.frac (-8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P06AtanH1 = N3.frac (2456534573844136319454072816395148429713384450013491610048796897654528140508525582429284350903663003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd173cd78490f7bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P06AtanH2 = N3.frac (1218205980755814498075105793411537214464835877636381721359595128548225984413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f734ff9b537a93f0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8644229966742891361129 : Int) * (1218205980755814498075105793411537214464835877636381721359595128548225984413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-10530452644514825712177254230684262652739273308442339240036159380135642768114252847236859508082277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P06AtanDown ^ 2)) * q11EdgeS001G027082P06AtanH2) = N3.frac (-10530452644514825712177254230684262652739273308442339240036159380135642768114252847236859508082277) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-10530452644514825712177254230684262652739273308442339240036159380135642768114252847236859508082277 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2456534573844136319454072816395148429713384450013491610048796897654528140508525582429284350903663003 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082P06AtanDown ^ 2)) * q11EdgeS001G027082P06AtanH2)) = N3.frac (2456534573844136319454072816395148429713384450013491610048796897654528140508525582429284350903663003) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2456534573844136319454072816395148429713384450013491610048796897654528140508525582429284350903663003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2456534573844136319454072816395148429713384450013491610048796897654528140508525582429284350903663003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082P06AtanDown ^ 2)) * q11EdgeS001G027082P06AtanH2)) = q11EdgeS001G027082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P06AtanDown ^ 2) 1 4 q11EdgeS001G027082P06AtanH2 q11EdgeS001G027082P06AtanH1 q11EdgeS001G027082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6d5269fd45781998 : q11EdgeS001G027082P06AtanH0 = N3.frac (8926260977793574801858522567597952525882509819175112655516941487703787930599173239155695714321501474477874141518119474937453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G027082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P06AtanH0_exact : hsum (-q11EdgeS001G027082P06AtanDown ^ 2) 0 6 = q11EdgeS001G027082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G027082P06AtanDown = N3.frac (92974351123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92974351123 : Int) * (92974351123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8644229966742891361129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanDown) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P06AtanDown ^ 2) = (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanDown) := pow_two q11EdgeS001G027082P06AtanDown
  have hBridge8 : (q11EdgeS001G027082P06AtanDown ^ 2) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P06AtanDown ^ 2)) = N3.frac (-8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P06AtanH0 = N3.frac (8926260977793574801858522567597952525882509819175112655516941487703787930599173239155695714321501474477874141518119474937453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6d5269fd45781998
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P06AtanH1 = N3.frac (2456534573844136319454072816395148429713384450013491610048796897654528140508525582429284350903663003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd173cd78490f7bf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8644229966742891361129 : Int) * (2456534573844136319454072816395148429713384450013491610048796897654528140508525582429284350903663003 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-21234849777563461299237363392483618669920752978146816441293182709556079689181500236025434794176111447530349367450589610387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P06AtanDown ^ 2)) * q11EdgeS001G027082P06AtanH1) = N3.frac (-21234849777563461299237363392483618669920752978146816441293182709556079689181500236025434794176111447530349367450589610387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-21234849777563461299237363392483618669920752978146816441293182709556079689181500236025434794176111447530349367450589610387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8926260977793574801858522567597952525882509819175112655516941487703787930599173239155695714321501474477874141518119474937453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082P06AtanDown ^ 2)) * q11EdgeS001G027082P06AtanH1)) = N3.frac (8926260977793574801858522567597952525882509819175112655516941487703787930599173239155695714321501474477874141518119474937453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8926260977793574801858522567597952525882509819175112655516941487703787930599173239155695714321501474477874141518119474937453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8926260977793574801858522567597952525882509819175112655516941487703787930599173239155695714321501474477874141518119474937453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082P06AtanDown ^ 2)) * q11EdgeS001G027082P06AtanH1)) = q11EdgeS001G027082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P06AtanDown ^ 2) 0 5 q11EdgeS001G027082P06AtanH1 q11EdgeS001G027082P06AtanH0 q11EdgeS001G027082P06AtanH1_exact hBridge33
theorem q11EdgeS001G027082P06AtanP0_exact : (q11EdgeS001G027082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G027082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G027082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a97320af1878f4f2 : q11EdgeS001G027082P06AtanP1 = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G027082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P06AtanP1_exact : (q11EdgeS001G027082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G027082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G027082P06AtanP1 = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a97320af1878f4f2
  have hBridge2 : q11EdgeS001G027082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082P06AtanDown = N3.frac (92974351123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92974351123 : Int) * (92974351123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8644229966742891361129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanDown) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P06AtanDown ^ 2) = (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanDown) := pow_two q11EdgeS001G027082P06AtanDown
  have hBridge10 : (q11EdgeS001G027082P06AtanDown ^ 2) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8644229966742891361129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8644229966742891361129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P06AtanP0 * (q11EdgeS001G027082P06AtanDown ^ 2)) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8644229966742891361129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8644229966742891361129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P06AtanP0 * (q11EdgeS001G027082P06AtanDown ^ 2)) = q11EdgeS001G027082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P06AtanDown ^ 2) 0 q11EdgeS001G027082P06AtanP0 q11EdgeS001G027082P06AtanP1 q11EdgeS001G027082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bc65fd162f3d3e25 : q11EdgeS001G027082P06AtanP2 = N3.frac (74722711717935808687259546357668098292154641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G027082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P06AtanP2_exact : (q11EdgeS001G027082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G027082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G027082P06AtanP2 = N3.frac (74722711717935808687259546357668098292154641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bc65fd162f3d3e25
  have hBridge2 : q11EdgeS001G027082P06AtanP1 = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a97320af1878f4f2
  have hBridge3 : q11EdgeS001G027082P06AtanDown = N3.frac (92974351123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92974351123 : Int) * (92974351123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8644229966742891361129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanDown) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P06AtanDown ^ 2) = (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanDown) := pow_two q11EdgeS001G027082P06AtanDown
  have hBridge10 : (q11EdgeS001G027082P06AtanDown ^ 2) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8644229966742891361129 : Int) * (8644229966742891361129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (74722711717935808687259546357668098292154641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P06AtanP1 * (q11EdgeS001G027082P06AtanDown ^ 2)) = N3.frac (74722711717935808687259546357668098292154641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74722711717935808687259546357668098292154641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (74722711717935808687259546357668098292154641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P06AtanP1 * (q11EdgeS001G027082P06AtanDown ^ 2)) = q11EdgeS001G027082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P06AtanDown ^ 2) 1 q11EdgeS001G027082P06AtanP1 q11EdgeS001G027082P06AtanP2 q11EdgeS001G027082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e01fe7eeb0d61cd4 : q11EdgeS001G027082P06AtanP3 = N3.frac (645920303828470914134239303882448316213823698244851927554644349689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G027082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P06AtanP3_exact : (q11EdgeS001G027082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G027082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G027082P06AtanP3 = N3.frac (645920303828470914134239303882448316213823698244851927554644349689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e01fe7eeb0d61cd4
  have hBridge2 : q11EdgeS001G027082P06AtanP2 = N3.frac (74722711717935808687259546357668098292154641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bc65fd162f3d3e25
  have hBridge3 : q11EdgeS001G027082P06AtanDown = N3.frac (92974351123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92974351123 : Int) * (92974351123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8644229966742891361129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanDown) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P06AtanDown ^ 2) = (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanDown) := pow_two q11EdgeS001G027082P06AtanDown
  have hBridge10 : (q11EdgeS001G027082P06AtanDown ^ 2) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74722711717935808687259546357668098292154641 : Int) * (8644229966742891361129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (645920303828470914134239303882448316213823698244851927554644349689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P06AtanP2 * (q11EdgeS001G027082P06AtanDown ^ 2)) = N3.frac (645920303828470914134239303882448316213823698244851927554644349689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (645920303828470914134239303882448316213823698244851927554644349689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (645920303828470914134239303882448316213823698244851927554644349689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P06AtanP2 * (q11EdgeS001G027082P06AtanDown ^ 2)) = q11EdgeS001G027082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P06AtanDown ^ 2) 2 q11EdgeS001G027082P06AtanP2 q11EdgeS001G027082P06AtanP3 q11EdgeS001G027082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3e1aca183c696da8 : q11EdgeS001G027082P06AtanP4 = N3.frac (5583483646481741413610594324379611797546019959654172324395472406832365622039970257838881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G027082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P06AtanP4_exact : (q11EdgeS001G027082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G027082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G027082P06AtanP4 = N3.frac (5583483646481741413610594324379611797546019959654172324395472406832365622039970257838881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3e1aca183c696da8
  have hBridge2 : q11EdgeS001G027082P06AtanP3 = N3.frac (645920303828470914134239303882448316213823698244851927554644349689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e01fe7eeb0d61cd4
  have hBridge3 : q11EdgeS001G027082P06AtanDown = N3.frac (92974351123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92974351123 : Int) * (92974351123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8644229966742891361129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanDown) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P06AtanDown ^ 2) = (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanDown) := pow_two q11EdgeS001G027082P06AtanDown
  have hBridge10 : (q11EdgeS001G027082P06AtanDown ^ 2) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (645920303828470914134239303882448316213823698244851927554644349689 : Int) * (8644229966742891361129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5583483646481741413610594324379611797546019959654172324395472406832365622039970257838881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P06AtanP3 * (q11EdgeS001G027082P06AtanDown ^ 2)) = N3.frac (5583483646481741413610594324379611797546019959654172324395472406832365622039970257838881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5583483646481741413610594324379611797546019959654172324395472406832365622039970257838881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5583483646481741413610594324379611797546019959654172324395472406832365622039970257838881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P06AtanP3 * (q11EdgeS001G027082P06AtanDown ^ 2)) = q11EdgeS001G027082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P06AtanDown ^ 2) 3 q11EdgeS001G027082P06AtanP3 q11EdgeS001G027082P06AtanP4 q11EdgeS001G027082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2368540680794b7a : q11EdgeS001G027082P06AtanP5 = N3.frac (48264916655736341365372232844675147643807442956052296553311305156060552277102798688847861806596649388068256649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G027082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P06AtanP5_exact : (q11EdgeS001G027082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G027082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G027082P06AtanP5 = N3.frac (48264916655736341365372232844675147643807442956052296553311305156060552277102798688847861806596649388068256649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2368540680794b7a
  have hBridge2 : q11EdgeS001G027082P06AtanP4 = N3.frac (5583483646481741413610594324379611797546019959654172324395472406832365622039970257838881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3e1aca183c696da8
  have hBridge3 : q11EdgeS001G027082P06AtanDown = N3.frac (92974351123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92974351123 : Int) * (92974351123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8644229966742891361129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanDown) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P06AtanDown ^ 2) = (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanDown) := pow_two q11EdgeS001G027082P06AtanDown
  have hBridge10 : (q11EdgeS001G027082P06AtanDown ^ 2) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5583483646481741413610594324379611797546019959654172324395472406832365622039970257838881 : Int) * (8644229966742891361129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (48264916655736341365372232844675147643807442956052296553311305156060552277102798688847861806596649388068256649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P06AtanP4 * (q11EdgeS001G027082P06AtanDown ^ 2)) = N3.frac (48264916655736341365372232844675147643807442956052296553311305156060552277102798688847861806596649388068256649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48264916655736341365372232844675147643807442956052296553311305156060552277102798688847861806596649388068256649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (48264916655736341365372232844675147643807442956052296553311305156060552277102798688847861806596649388068256649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P06AtanP4 * (q11EdgeS001G027082P06AtanDown ^ 2)) = q11EdgeS001G027082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P06AtanDown ^ 2) 4 q11EdgeS001G027082P06AtanP4 q11EdgeS001G027082P06AtanP5 q11EdgeS001G027082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b5c2cc02532bc615 : q11EdgeS001G027082P06AtanP6 = N3.frac (417213038897864177454913723242942299163797232807490031494854814471584723303690847533284555542223117725839064793657356047933714396721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G027082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P06AtanP6_exact : (q11EdgeS001G027082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G027082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G027082P06AtanP6 = N3.frac (417213038897864177454913723242942299163797232807490031494854814471584723303690847533284555542223117725839064793657356047933714396721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b5c2cc02532bc615
  have hBridge2 : q11EdgeS001G027082P06AtanP5 = N3.frac (48264916655736341365372232844675147643807442956052296553311305156060552277102798688847861806596649388068256649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2368540680794b7a
  have hBridge3 : q11EdgeS001G027082P06AtanDown = N3.frac (92974351123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92974351123 : Int) * (92974351123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8644229966742891361129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanDown) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P06AtanDown ^ 2) = (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanDown) := pow_two q11EdgeS001G027082P06AtanDown
  have hBridge10 : (q11EdgeS001G027082P06AtanDown ^ 2) = N3.frac (8644229966742891361129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48264916655736341365372232844675147643807442956052296553311305156060552277102798688847861806596649388068256649 : Int) * (8644229966742891361129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (417213038897864177454913723242942299163797232807490031494854814471584723303690847533284555542223117725839064793657356047933714396721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P06AtanP5 * (q11EdgeS001G027082P06AtanDown ^ 2)) = N3.frac (417213038897864177454913723242942299163797232807490031494854814471584723303690847533284555542223117725839064793657356047933714396721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (417213038897864177454913723242942299163797232807490031494854814471584723303690847533284555542223117725839064793657356047933714396721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (417213038897864177454913723242942299163797232807490031494854814471584723303690847533284555542223117725839064793657356047933714396721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P06AtanP5 * (q11EdgeS001G027082P06AtanDown ^ 2)) = q11EdgeS001G027082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P06AtanDown ^ 2) 5 q11EdgeS001G027082P06AtanP5 q11EdgeS001G027082P06AtanP6 q11EdgeS001G027082P06AtanP5_exact hBridge19
def q11EdgeS001G027082P06AtanSeries : QI := ⟨((13042947364838198901858627460182364620927986657492587946719035184417292356973648600841289733040959703060640805654309791124306296930216074378832917465786516097477 : Rat) / (45045 * 2 ^ 520)), ((13042947364979086880780802406540067003276034605440463350742345034025783080193387386625036888862482270796042239134454383227037272303233876691598444122339260118587 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G027082P06AtanShifted : QI := ⟨((13042947364838198901858627460182364620927986657492587946719035184417292356973648600841289733040959703060640805654309791124306296930216074378832917465786516097477 : Rat) / (45045 * 2 ^ 520)), ((13042947364979086880780802406540067003276034605440463350742345034025783080193387386625036888862482270796042239134454383227037272303233876691598444122339260118587 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G027082P06AtanPositive : QI := ⟨((4383500117447716777947474539046970625313879677154052255113507220758531169328124805721896724954435129622056849591079591369933468360820895005119209364703029185932186735735843057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4383500117450404002901988794052981838022857324013877938663446645890250352365599872900265849129733650852850863206003691161939231533725690469414995774656543944470499509648905999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G027082P06AtanValue : QI := ⟨((817177564283 : Rat) / 549755813888), ((204294391071 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_66be15a59ec20f86 : q11EdgeS001G027082P06AtanSeries.lo = N3.frac (13042947364838198901858627460182364620927986657492587946719035184417292356973648600841289733040959703060640805654309791124306296930216074378832917465786516097477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_554d8b2e11df2e13 : q11EdgeS001G027082P06AtanSeries.hi = N3.frac (13042947364979086880780802406540067003276034605440463350742345034025783080193387386625036888862482270796042239134454383227037272303233876691598444122339260118587) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P06AtanSeries_exact : atser q11EdgeS001G027082P06AtanRatio = q11EdgeS001G027082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G027082P06AtanRatio q11EdgeS001G027082P06AtanDown q11EdgeS001G027082P06AtanUp q11EdgeS001G027082P06AtanH0 q11EdgeS001G027082P06AtanP6 q11EdgeS001G027082P06AtanSeries
    q11EdgeS001G027082P06AtanDown_exact q11EdgeS001G027082P06AtanUp_exact q11EdgeS001G027082P06AtanH0_exact q11EdgeS001G027082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P06AtanDown = N3.frac (92974351123) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G027082P06AtanUp = N3.frac (23243587781) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G027082P06AtanH0 = N3.frac (8926260977793574801858522567597952525882509819175112655516941487703787930599173239155695714321501474477874141518119474937453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6d5269fd45781998
  have hBridge7 : q11EdgeS001G027082P06AtanP6 = N3.frac (417213038897864177454913723242942299163797232807490031494854814471584723303690847533284555542223117725839064793657356047933714396721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b5c2cc02532bc615
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (92974351123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92974351123 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G027082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (92974351123 : Int) * (8926260977793574801858522567597952525882509819175112655516941487703787930599173239155695714321501474477874141518119474937453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (829913322364913129441359430169871540837285213372482162257113060952817966076657088510766905408673577796668093528107832329499153685309719 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanH0) = N3.frac (829913322364913129441359430169871540837285213372482162257113060952817966076657088510766905408673577796668093528107832329499153685309719) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (92974351123 : Int) * (417213038897864177454913723242942299163797232807490031494854814471584723303690847533284555542223117725839064793657356047933714396721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (38790111571583880969456729006460563554083793213019353252524960088588139770680153420401056696455647799449926459915446564552416780950338373867683 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanP6) = N3.frac (38790111571583880969456729006460563554083793213019353252524960088588139770680153420401056696455647799449926459915446564552416780950338373867683) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (38790111571583880969456729006460563554083793213019353252524960088588139770680153420401056696455647799449926459915446564552416780950338373867683 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (38790111571583880969456729006460563554083793213019353252524960088588139770680153420401056696455647799449926459915446564552416780950338373867683 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanP6) / (13 : Rat)) = N3.frac (38790111571583880969456729006460563554083793213019353252524960088588139770680153420401056696455647799449926459915446564552416780950338373867683) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((829913322364913129441359430169871540837285213372482162257113060952817966076657088510766905408673577796668093528107832329499153685309719 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (38790111571583880969456729006460563554083793213019353252524960088588139770680153420401056696455647799449926459915446564552416780950338373867683 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13042947364838198901858627460182364620927986657492587946719035184417292356973648600841289733040959703060640805654309791124306296930216074378832917465786516097477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanH0) - ((q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanP6) / (13 : Rat))) = N3.frac (13042947364838198901858627460182364620927986657492587946719035184417292356973648600841289733040959703060640805654309791124306296930216074378832917465786516097477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((829913322364913129441359430169871540837285213372482162257113060952817966076657088510766905408673577796668093528107832329499153685309719 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (38790111571583880969456729006460563554083793213019353252524960088588139770680153420401056696455647799449926459915446564552416780950338373867683 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13042947364838467717331818536477482956060001429198017747406001408535332354947062516649900546504163082383547243293559979114673510974908422627124903310717419140667 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanH0) + ((q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanP6) / (13 : Rat))) = N3.frac (13042947364838467717331818536477482956060001429198017747406001408535332354947062516649900546504163082383547243293559979114673510974908422627124903310717419140667) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23243587781 : Int) * 1099511627776 - (92974351123 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G027082P06AtanUp - q11EdgeS001G027082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13042947364838467717331818536477482956060001429198017747406001408535332354947062516649900546504163082383547243293559979114673510974908422627124903310717419140667 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13042947364979086880780802406540067003276034605440463350742345034025783080193387386625036888862482270796042239134454383227037272303233876691598444122339260118587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanH0) + ((q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G027082P06AtanUp - q11EdgeS001G027082P06AtanDown)) = N3.frac (13042947364979086880780802406540067003276034605440463350742345034025783080193387386625036888862482270796042239134454383227037272303233876691598444122339260118587) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G027082P06AtanSeries.lo = N3.frac (13042947364838198901858627460182364620927986657492587946719035184417292356973648600841289733040959703060640805654309791124306296930216074378832917465786516097477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66be15a59ec20f86
  have hBridge52 : q11EdgeS001G027082P06AtanSeries.hi = N3.frac (13042947364979086880780802406540067003276034605440463350742345034025783080193387386625036888862482270796042239134454383227037272303233876691598444122339260118587) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_554d8b2e11df2e13
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13042947364838198901858627460182364620927986657492587946719035184417292356973648600841289733040959703060640805654309791124306296930216074378832917465786516097477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13042947364838198901858627460182364620927986657492587946719035184417292356973648600841289733040959703060640805654309791124306296930216074378832917465786516097477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanH0) - ((q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanP6) / (13 : Rat))) = q11EdgeS001G027082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13042947364979086880780802406540067003276034605440463350742345034025783080193387386625036888862482270796042239134454383227037272303233876691598444122339260118587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13042947364979086880780802406540067003276034605440463350742345034025783080193387386625036888862482270796042239134454383227037272303233876691598444122339260118587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanH0) + ((q11EdgeS001G027082P06AtanDown * q11EdgeS001G027082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G027082P06AtanUp - q11EdgeS001G027082P06AtanDown)) = q11EdgeS001G027082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_be2d2f3150747874 : q11EdgeS001G027082P06AtanShifted.lo = N3.frac (13042947364838198901858627460182364620927986657492587946719035184417292356973648600841289733040959703060640805654309791124306296930216074378832917465786516097477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8d7ffac3921176bd : q11EdgeS001G027082P06AtanShifted.hi = N3.frac (13042947364979086880780802406540067003276034605440463350742345034025783080193387386625036888862482270796042239134454383227037272303233876691598444122339260118587) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P06AtanShifted_exact : atanS q11EdgeS001G027082P06AtanReduced = q11EdgeS001G027082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G027082P06AtanReduced q11EdgeS001G027082P06AtanRatio q11EdgeS001G027082P06AtanIndex q11EdgeS001G027082P06AtanSeries q11EdgeS001G027082P06AtanShifted
    q11EdgeS001G027082P06AtanIndex_exact q11EdgeS001G027082P06AtanRatio_exact q11EdgeS001G027082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P06AtanSeries.lo = N3.frac (13042947364838198901858627460182364620927986657492587946719035184417292356973648600841289733040959703060640805654309791124306296930216074378832917465786516097477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66be15a59ec20f86
  have hBridge5 : q11EdgeS001G027082P06AtanSeries.hi = N3.frac (13042947364979086880780802406540067003276034605440463350742345034025783080193387386625036888862482270796042239134454383227037272303233876691598444122339260118587) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_554d8b2e11df2e13
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13042947364838198901858627460182364620927986657492587946719035184417292356973648600841289733040959703060640805654309791124306296930216074378832917465786516097477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13042947364838198901858627460182364620927986657492587946719035184417292356973648600841289733040959703060640805654309791124306296930216074378832917465786516097477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G027082P06AtanSeries.lo) = N3.frac (13042947364838198901858627460182364620927986657492587946719035184417292356973648600841289733040959703060640805654309791124306296930216074378832917465786516097477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13042947364979086880780802406540067003276034605440463350742345034025783080193387386625036888862482270796042239134454383227037272303233876691598444122339260118587 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13042947364979086880780802406540067003276034605440463350742345034025783080193387386625036888862482270796042239134454383227037272303233876691598444122339260118587 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G027082P06AtanSeries.hi) = N3.frac (13042947364979086880780802406540067003276034605440463350742345034025783080193387386625036888862482270796042239134454383227037272303233876691598444122339260118587) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G027082P06AtanShifted.lo = N3.frac (13042947364838198901858627460182364620927986657492587946719035184417292356973648600841289733040959703060640805654309791124306296930216074378832917465786516097477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be2d2f3150747874
  have hBridge17 : q11EdgeS001G027082P06AtanShifted.hi = N3.frac (13042947364979086880780802406540067003276034605440463350742345034025783080193387386625036888862482270796042239134454383227037272303233876691598444122339260118587) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d7ffac3921176bd
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (13042947364838198901858627460182364620927986657492587946719035184417292356973648600841289733040959703060640805654309791124306296930216074378832917465786516097477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13042947364838198901858627460182364620927986657492587946719035184417292356973648600841289733040959703060640805654309791124306296930216074378832917465786516097477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G027082P06AtanSeries.lo) = q11EdgeS001G027082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (13042947364979086880780802406540067003276034605440463350742345034025783080193387386625036888862482270796042239134454383227037272303233876691598444122339260118587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13042947364979086880780802406540067003276034605440463350742345034025783080193387386625036888862482270796042239134454383227037272303233876691598444122339260118587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G027082P06AtanSeries.hi) = q11EdgeS001G027082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G027082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3722f386c63c9588 : q11EdgeS001G027082P06AtanPositive.lo = N3.frac (4383500117447716777947474539046970625313879677154052255113507220758531169328124805721896724954435129622056849591079591369933468360820895005119209364703029185932186735735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e895621773a5674e : q11EdgeS001G027082P06AtanPositive.hi = N3.frac (4383500117450404002901988794052981838022857324013877938663446645890250352365599872900265849129733650852850863206003691161939231533725690469414995774656543944470499509648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P06AtanPositive_exact : atanP q11EdgeS001G027082P06AtanMagnitude = q11EdgeS001G027082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G027082P06AtanMagnitude q11EdgeS001G027082P06AtanReduced q11EdgeS001G027082P06AtanShifted q11EdgeS001G027082P06AtanPositive
    q11EdgeS001G027082P06AtanReduced_exact q11EdgeS001G027082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P06AtanMagnitude = N3.frac (438534866715879801729) (37082367887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt7 : (1 : Int) * 37082367887500000000 < (438534866715879801729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401452498828379801728 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G027082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G027082P06AtanShifted.lo = N3.frac (13042947364838198901858627460182364620927986657492587946719035184417292356973648600841289733040959703060640805654309791124306296930216074378832917465786516097477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be2d2f3150747874
  have hBridge24 : q11EdgeS001G027082P06AtanShifted.hi = N3.frac (13042947364979086880780802406540067003276034605440463350742345034025783080193387386625036888862482270796042239134454383227037272303233876691598444122339260118587) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d7ffac3921176bd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13042947364979086880780802406540067003276034605440463350742345034025783080193387386625036888862482270796042239134454383227037272303233876691598444122339260118587 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4383500117447716777947474539046970625313879677154052255113507220758531169328124805721896724954435129622056849591079591369933468360820895005119209364703029185932186735735843057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082P06AtanShifted.hi) = N3.frac (4383500117447716777947474539046970625313879677154052255113507220758531169328124805721896724954435129622056849591079591369933468360820895005119209364703029185932186735735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13042947364838198901858627460182364620927986657492587946719035184417292356973648600841289733040959703060640805654309791124306296930216074378832917465786516097477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4383500117450404002901988794052981838022857324013877938663446645890250352365599872900265849129733650852850863206003691161939231533725690469414995774656543944470499509648905999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082P06AtanShifted.lo) = N3.frac (4383500117450404002901988794052981838022857324013877938663446645890250352365599872900265849129733650852850863206003691161939231533725690469414995774656543944470499509648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G027082P06AtanPositive.lo = N3.frac (4383500117447716777947474539046970625313879677154052255113507220758531169328124805721896724954435129622056849591079591369933468360820895005119209364703029185932186735735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3722f386c63c9588
  have hBridge46 : q11EdgeS001G027082P06AtanPositive.hi = N3.frac (4383500117450404002901988794052981838022857324013877938663446645890250352365599872900265849129733650852850863206003691161939231533725690469414995774656543944470499509648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e895621773a5674e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4383500117447716777947474539046970625313879677154052255113507220758531169328124805721896724954435129622056849591079591369933468360820895005119209364703029185932186735735843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4383500117447716777947474539046970625313879677154052255113507220758531169328124805721896724954435129622056849591079591369933468360820895005119209364703029185932186735735843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082P06AtanShifted.hi) = q11EdgeS001G027082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4383500117450404002901988794052981838022857324013877938663446645890250352365599872900265849129733650852850863206003691161939231533725690469414995774656543944470499509648905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4383500117450404002901988794052981838022857324013877938663446645890250352365599872900265849129733650852850863206003691161939231533725690469414995774656543944470499509648905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082P06AtanShifted.lo) = q11EdgeS001G027082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G027082P06AtanValue_exact : atanI q11EdgeS001G027082P06AtanArgument = q11EdgeS001G027082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G027082P06AtanArgument q11EdgeS001G027082P06AtanMagnitude q11EdgeS001G027082P06AtanPositive q11EdgeS001G027082P06AtanValue
    q11EdgeS001G027082P06AtanMagnitude_exact q11EdgeS001G027082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P06AtanArgument = N3.frac (438534866715879801729) (37082367887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt7 : (0 : Int) * 37082367887500000000 ≤ (438534866715879801729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 438534866715879801729 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G027082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082P06AtanPositive.lo = N3.frac (4383500117447716777947474539046970625313879677154052255113507220758531169328124805721896724954435129622056849591079591369933468360820895005119209364703029185932186735735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3722f386c63c9588
  have hBridge10 : q11EdgeS001G027082P06AtanPositive.hi = N3.frac (4383500117450404002901988794052981838022857324013877938663446645890250352365599872900265849129733650852850863206003691161939231533725690469414995774656543944470499509648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e895621773a5674e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1634355128566 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4383500117447716777947474539046970625313879677154052255113507220758531169328124805721896724954435129622056849591079591369933468360820895005119209364703029185932186735735843057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2840644172282890212507331040909752858953390103617025038554844800026144162655611298209902741207856811313660933728505135635114098917262869095375895436857063360112748749737951232 rfl
  have hInt13 : (4383500117447716777947474539046970625313879677154052255113507220758531169328124805721896724954435129622056849591079591369933468360820895005119209364703029185932186735735843057 : Int) * 1099511627776 < ((1634355128566 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 108353426370743998187551556962231217278582715663172030290652393491662774525360008284435284968550243863572880002013732337089727504925281506367775068411775039887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G027082P06AtanPositive.lo) = N3.frac (1634355128566) 1099511627776 := root129_rdn_cert (1634355128566 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1634355128568 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4383500117450404002901988794052981838022857324013877938663446645890250352365599872900265849129733650852850863206003691161939231533725690469414995774656543944470499509648905999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2846281657567512082867793593593559850366449503942591482483589757367436347778227050677515364227470642837930128997705965876616471719276523639640485584488097465878453218101428223 rfl
  have hInt17 : (4383500117450404002901988794052981838022857324013877938663446645890250352365599872900265849129733650852850863206003691161939231533725690469414995774656543944470499509648905999 : Int) * 1099511627776 ≤ (1634355128568 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 102715941086122127827089004278424225865523315337605586361907436150370589402744255816822661948936412339303684732812902095587354702911626962103184920780740934121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G027082P06AtanPositive.hi) = N3.frac (1634355128568) 1099511627776 := root129_rup_cert (1634355128568 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G027082P06AtanValue.lo = N3.frac (817177564283) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G027082P06AtanValue.hi = N3.frac (204294391071) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1634355128566 : Int) * 549755813888 = (817177564283 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G027082P06AtanPositive.lo) = q11EdgeS001G027082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1634355128568 : Int) * 137438953472 = (204294391071 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G027082P06AtanPositive.hi) = q11EdgeS001G027082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G027082P06 : EV := ⟨⟨((-411321548863 : Rat) / 549755813888), ((-205660774431 : Rat) / 274877906944)⟩, ⟨((373521448899 : Rat) / 1099511627776), ((93380362225 : Rat) / 274877906944)⟩, ⟨((817177564283 : Rat) / 549755813888), ((204294391071 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G027082P06AtU_exact : edge q11EdgeS001G027082P06U q11EdgeS001G027082Y = q11EdgeS001G027082P06 := by
  refine q11Edge082_exact q11EdgeS001G027082P06U q11EdgeS001G027082Y q11EdgeS001G027082P06LogArgument q11EdgeS001G027082P06AtanArgument q11EdgeS001G027082P06LogValue q11EdgeS001G027082P06AtanValue q11EdgeS001G027082P06
    q11EdgeS001G027082P06LogArgument_exact q11EdgeS001G027082P06AtanArgument_exact q11EdgeS001G027082P06LogValue_exact q11EdgeS001G027082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P06U = N3.frac (438534866715879801729) (313339100403512605000) := rfl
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
  have hInt18 : (0 : Int) * 313339100403512605000 ≤ (438534866715879801729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 438534866715879801729 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G027082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62667820080702521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62667820080702520 rfl
  have hInt22 : (0 : Int) * 62667820080702521 ≤ (7416473577500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7416473577500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G027082P06LogValue.lo = N3.frac (373521448899) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G027082P06LogValue.hi = N3.frac (93380362225) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (373521448899 : Int) * (1099511627776 : Int) = (373521448899 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P06LogValue.lo) = N3.frac (373521448899) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (93380362225 : Int) * (274877906944 : Int) = (93380362225 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P06LogValue.hi) = N3.frac (93380362225) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G027082P06AtanValue.lo = N3.frac (817177564283) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G027082P06AtanValue.hi = N3.frac (204294391071) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((373521448899 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-725990178877 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P06LogValue.lo) - (1 : Rat)) = N3.frac (-725990178877) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344519984330533642751684116480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (438534866715879801729 : Int) * (-725990178877 : Int) * (344519984330533642751684116480000 : Int) = (-318372006330862930793668003878333 : Int) * 313339100403512605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P06LogValue.lo) - (1 : Rat))) = N3.frac (-318372006330862930793668003878333) (344519984330533642751684116480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1076624951032917633599012864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7416473577500000 : Int) * (817177564283 : Int) * (1076624951032917633599012864 : Int) = (189392994175958663513515625 : Int) * 62667820080702521 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G027082Y * q11EdgeS001G027082P06AtanValue.lo) = N3.frac (189392994175958663513515625) (1076624951032917633599012864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344519984330533642751684116480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1076624951032917633599012864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344519984330533642751684116480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-318372006330862930793668003878333 : Int) * 1076624951032917633599012864 + (189392994175958663513515625 : Int) * 344519984330533642751684116480000) * (344519984330533642751684116480000 : Int) = (-257766248194556158469343003878333 : Int) * 344519984330533642751684116480000 * 1076624951032917633599012864 := rfl
  have hBridge57 : ((q11EdgeS001G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P06AtanValue.lo)) = N3.frac (-257766248194556158469343003878333) (344519984330533642751684116480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((93380362225 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-181497544719 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P06LogValue.hi) - (1 : Rat)) = N3.frac (-181497544719) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86129996082633410687921029120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (438534866715879801729 : Int) * (-181497544719 : Int) * (86129996082633410687921029120000 : Int) = (-79593001582606098981738031019151 : Int) * 313339100403512605000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P06LogValue.hi) - (1 : Rat))) = N3.frac (-79593001582606098981738031019151) (86129996082633410687921029120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269156237758229408399753216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7416473577500000 : Int) * (204294391071 : Int) * (269156237758229408399753216 : Int) = (47348248544047607078203125 : Int) * 62667820080702521 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G027082Y * q11EdgeS001G027082P06AtanValue.hi) = N3.frac (47348248544047607078203125) (269156237758229408399753216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86129996082633410687921029120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269156237758229408399753216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86129996082633410687921029120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-79593001582606098981738031019151 : Int) * 269156237758229408399753216 + (47348248544047607078203125 : Int) * 86129996082633410687921029120000) * (86129996082633410687921029120000 : Int) = (-64441562048510864716713031019151 : Int) * 86129996082633410687921029120000 * 269156237758229408399753216 := rfl
  have hBridge77 : ((q11EdgeS001G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P06AtanValue.hi)) = N3.frac (-64441562048510864716713031019151) (86129996082633410687921029120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344519984330533642751684116480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-822643097726 : Int) * 344519984330533642751684116480000 ≤ (-257766248194556158469343003878333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74313219431713396995209237102592 rfl
  have hInt80 : (-257766248194556158469343003878333 : Int) * 1099511627776 < ((-822643097726 : Int)+1) * 344519984330533642751684116480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270206764898820245756474879377407 rfl
  have hBridge81 : (rdn ((q11EdgeS001G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P06AtanValue.lo))) = N3.frac (-822643097726) 1099511627776 := root129_rdn_cert (-822643097726 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86129996082633410687921029120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-822643097724 : Int)-1) * 86129996082633410687921029120000 < (-64441562048510864716713031019151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73378102399008787309234512461823 rfl
  have hInt84 : (-64441562048510864716713031019151 : Int) * 1099511627776 ≤ (-822643097724 : Int) * 86129996082633410687921029120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12751893683624623378686516658176 rfl
  have hBridge85 : (rup ((q11EdgeS001G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P06AtanValue.hi))) = N3.frac (-822643097724) 1099511627776 := root129_rup_cert (-822643097724 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G027082P06.g.lo = N3.frac (-411321548863) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-822643097726 : Int) * 549755813888 = (-411321548863 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P06AtanValue.lo))) = q11EdgeS001G027082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G027082P06.g.hi = N3.frac (-205660774431) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-822643097724 : Int) * 274877906944 = (-205660774431 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P06AtanValue.hi))) = q11EdgeS001G027082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G027082P06.l.lo = N3.frac (373521448899) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (373521448899 : Int) * 1099511627776 = (373521448899 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P06LogValue.lo) = q11EdgeS001G027082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G027082P06.l.hi = N3.frac (93380362225) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (93380362225 : Int) * 274877906944 = (93380362225 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P06LogValue.hi) = q11EdgeS001G027082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G027082P06.a.lo = N3.frac (817177564283) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (817177564283 : Int) * 549755813888 = (817177564283 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G027082P06AtanValue.lo = q11EdgeS001G027082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G027082P06.a.hi = N3.frac (204294391071) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (204294391071 : Int) * 137438953472 = (204294391071 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G027082P06AtanValue.hi = q11EdgeS001G027082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G027082P06_exact : edge (q11EdgeS001G027082X - pinnedEdge 6) q11EdgeS001G027082Y = q11EdgeS001G027082P06 := by
  rw [q11EdgeS001G027082P06U_exact]
  exact q11EdgeS001G027082P06AtU_exact

end Li2Lean.P0.Q11Data
end
