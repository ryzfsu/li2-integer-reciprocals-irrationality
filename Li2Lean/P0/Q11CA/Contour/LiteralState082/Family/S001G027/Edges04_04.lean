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
def q11EdgeS001G027082P04U : Rat := ((516869641816757952979 : Rat) / 313339100403512605000)
def q11EdgeS001G027082P04LogArgument : Rat := ((268529328639927552760051024832446374974441 : Rat) / 98181391841682553141533422393886025000000)
def q11EdgeS001G027082P04AtanArgument : Rat := ((516869641816757952979 : Rat) / 37082367887500000000)
theorem q11EdgeS001G027082P04U_exact : q11EdgeS001G027082X - pinnedEdge 4 = q11EdgeS001G027082P04U := by
  have hBridge1 : q11EdgeS001G027082X = N3.frac (751873967119392406729) (313339100403512605000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751873967119392406729 : Int) * 32 - (24 : Int) * 313339100403512605000) * (313339100403512605000 : Int) = (516869641816757952979 : Int) * 313339100403512605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G027082X - pinnedEdge 4) = N3.frac (516869641816757952979) (313339100403512605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G027082P04U = N3.frac (516869641816757952979) (313339100403512605000) := rfl
  have hInt9 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (516869641816757952979 : Int) * 313339100403512605000 = (516869641816757952979 : Int) * 313339100403512605000 := rfl
  have hBridge12 : (q11EdgeS001G027082X - pinnedEdge 4) = q11EdgeS001G027082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G027082P04LogArgument_exact : q11EdgeS001G027082P04U ^ 2 + q11EdgeS001G027082Y ^ 2 = q11EdgeS001G027082P04LogArgument := by
  have hBridge1 : q11EdgeS001G027082P04U = N3.frac (516869641816757952979) (313339100403512605000) := rfl
  have hInt2 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (516869641816757952979 : Int) * (516869641816757952979 : Int) * (98181391841682553141533422393886025000000 : Int) = (267154226631783661547394774832446374974441 : Int) * 313339100403512605000 * 313339100403512605000 := rfl
  have hBridge6 : (q11EdgeS001G027082P04U * q11EdgeS001G027082P04U) = N3.frac (267154226631783661547394774832446374974441) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P04U ^ 2) = (q11EdgeS001G027082P04U * q11EdgeS001G027082P04U) := pow_two q11EdgeS001G027082P04U
  have hBridge8 : (q11EdgeS001G027082P04U ^ 2) = N3.frac (267154226631783661547394774832446374974441) (98181391841682553141533422393886025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((267154226631783661547394774832446374974441 : Int) * 3927255673667302125661336895755441 + (55004080325755648506250000000000 : Int) * 98181391841682553141533422393886025000000) * (98181391841682553141533422393886025000000 : Int) = (268529328639927552760051024832446374974441 : Int) * 98181391841682553141533422393886025000000 * 3927255673667302125661336895755441 := rfl
  have hBridge21 : ((q11EdgeS001G027082P04U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = N3.frac (268529328639927552760051024832446374974441) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G027082P04LogArgument = N3.frac (268529328639927552760051024832446374974441) (98181391841682553141533422393886025000000) := rfl
  have hInt23 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (268529328639927552760051024832446374974441 : Int) * 98181391841682553141533422393886025000000 = (268529328639927552760051024832446374974441 : Int) * 98181391841682553141533422393886025000000 := rfl
  have hBridge26 : ((q11EdgeS001G027082P04U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = q11EdgeS001G027082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G027082P04AtanArgument_exact : q11EdgeS001G027082P04U / q11EdgeS001G027082Y = q11EdgeS001G027082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G027082P04U = N3.frac (516869641816757952979) (313339100403512605000) := rfl
  have hBridge2 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7416473577500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (516869641816757952979 : Int) * 62667820080702521 * (37082367887500000000 : Int) = (516869641816757952979 : Int) * 313339100403512605000 * (7416473577500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G027082P04U / q11EdgeS001G027082Y) = N3.frac (516869641816757952979) (37082367887500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G027082P04AtanArgument = N3.frac (516869641816757952979) (37082367887500000000) := rfl
  have hInt10 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (516869641816757952979 : Int) * 37082367887500000000 = (516869641816757952979 : Int) * 37082367887500000000 := rfl
  have hBridge13 : (q11EdgeS001G027082P04U / q11EdgeS001G027082Y) = q11EdgeS001G027082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G027082P04LogK : Int := 2
def q11EdgeS001G027082P04LogDown : Rat := ((751800095975 : Rat) / 1099511627776)
def q11EdgeS001G027082P04LogUp : Rat := ((93975011997 : Rat) / 137438953472)
def q11EdgeS001G027082P04LogY : Rat := ((-347711531801 : Rat) / 1851311723751)
theorem q11EdgeS001G027082P04LogK_exact : logRed q11EdgeS001G027082P04LogArgument = q11EdgeS001G027082P04LogK := by
  have hBridge1 : q11EdgeS001G027082P04LogArgument = N3.frac (268529328639927552760051024832446374974441) (98181391841682553141533422393886025000000) := rfl
  have hInt2 : (98181391841682553141533422393886025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (14970030883270158038128293929129562515161 : Int) * 268529328639927552760051024832446374974441 + (-40943525727213071768448353997007806307642 : Int) * 98181391841682553141533422393886025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G027082P04LogArgument.num = (268529328639927552760051024832446374974441 : Int) ∧ q11EdgeS001G027082P04LogArgument.den = (98181391841682553141533422393886025000000 : Nat) := N3.canonical hInt2 (14970030883270158038128293929129562515161) (-40943525727213071768448353997007806307642) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 268529328639927552760051024832446374974441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (268529328639927552760051024832446374974441 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 268529328639927552760051024832446374974441 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (268529328639927552760051024832446374974441 : Int) * 1 * (196362783683365106283066844787772050000000 : Int) = (268529328639927552760051024832446374974441 : Int) * 98181391841682553141533422393886025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G027082P04LogArgument / pow2z (1 : Int)) = N3.frac (268529328639927552760051024832446374974441) (196362783683365106283066844787772050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (196362783683365106283066844787772050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196362783683365106283066844787772049999999 rfl
  have hInt41 : (4 : Int) * 196362783683365106283066844787772050000000 < (268529328639927552760051024832446374974441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20136851186322233147885695346250924923322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G027082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G027082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G027082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 268529328639927552760051024832446374974441 : Int) - (Nat.log2 98181391841682553141533422393886025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G027082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G027082P04LogDown_exact : rdn (q11EdgeS001G027082P04LogArgument / pow2z q11EdgeS001G027082P04LogK) = q11EdgeS001G027082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G027082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G027082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P04LogArgument = N3.frac (268529328639927552760051024832446374974441) (98181391841682553141533422393886025000000) := rfl
  have hInt10 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392725567366730212566133689575544100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (268529328639927552760051024832446374974441 : Int) * 1 * (392725567366730212566133689575544100000000 : Int) = (268529328639927552760051024832446374974441 : Int) * 98181391841682553141533422393886025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P04LogArgument / pow2z q11EdgeS001G027082P04LogK) = N3.frac (268529328639927552760051024832446374974441) (392725567366730212566133689575544100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392725567366730212566133689575544100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (751800095975 : Int) * 392725567366730212566133689575544100000000 ≤ (268529328639927552760051024832446374974441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 339097892764365000765200015533096805673216 rfl
  have hInt18 : (268529328639927552760051024832446374974441 : Int) * 1099511627776 < ((751800095975 : Int)+1) * 392725567366730212566133689575544100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53627674602365211800933674042447294326783 rfl
  have hBridge19 : (rdn (q11EdgeS001G027082P04LogArgument / pow2z q11EdgeS001G027082P04LogK)) = N3.frac (751800095975) 1099511627776 := root129_rdn_cert (751800095975 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082P04LogDown = N3.frac (751800095975) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751800095975 : Int) * 1099511627776 = (751800095975 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G027082P04LogArgument / pow2z q11EdgeS001G027082P04LogK)) = q11EdgeS001G027082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082P04LogUp_exact : rup (q11EdgeS001G027082P04LogArgument / pow2z q11EdgeS001G027082P04LogK) = q11EdgeS001G027082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G027082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G027082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P04LogArgument = N3.frac (268529328639927552760051024832446374974441) (98181391841682553141533422393886025000000) := rfl
  have hInt10 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392725567366730212566133689575544100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (268529328639927552760051024832446374974441 : Int) * 1 * (392725567366730212566133689575544100000000 : Int) = (268529328639927552760051024832446374974441 : Int) * 98181391841682553141533422393886025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P04LogArgument / pow2z q11EdgeS001G027082P04LogK) = N3.frac (268529328639927552760051024832446374974441) (392725567366730212566133689575544100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392725567366730212566133689575544100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((751800095976 : Int)-1) * 392725567366730212566133689575544100000000 < (268529328639927552760051024832446374974441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 339097892764365000765200015533096805673215 rfl
  have hInt18 : (268529328639927552760051024832446374974441 : Int) * 1099511627776 ≤ (751800095976 : Int) * 392725567366730212566133689575544100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53627674602365211800933674042447294326784 rfl
  have hBridge19 : (rup (q11EdgeS001G027082P04LogArgument / pow2z q11EdgeS001G027082P04LogK)) = N3.frac (751800095976) 1099511627776 := root129_rup_cert (751800095976 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082P04LogUp = N3.frac (93975011997) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751800095976 : Int) * 137438953472 = (93975011997 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G027082P04LogArgument / pow2z q11EdgeS001G027082P04LogK)) = q11EdgeS001G027082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082P04LogY_exact : logCoordinate q11EdgeS001G027082P04LogDown = q11EdgeS001G027082P04LogY := by
  have hBridge1 : q11EdgeS001G027082P04LogDown = N3.frac (751800095975) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751800095975 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-347711531801 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G027082P04LogDown - (1 : Rat)) = N3.frac (-347711531801) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((751800095975 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1851311723751 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G027082P04LogDown + (1 : Rat)) = N3.frac (1851311723751) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-347711531801 : Int) * 1099511627776 * (1851311723751 : Int) = (-347711531801 : Int) * 1099511627776 * (1851311723751 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G027082P04LogDown - (1 : Rat)) / (q11EdgeS001G027082P04LogDown + (1 : Rat))) = N3.frac (-347711531801) (1851311723751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G027082P04LogDown = ((q11EdgeS001G027082P04LogDown - (1 : Rat)) / (q11EdgeS001G027082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G027082P04LogDown = N3.frac (-347711531801) (1851311723751) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G027082P04LogY = N3.frac (-347711531801) (1851311723751) := rfl
  have hInt23 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-347711531801 : Int) * 1851311723751 = (-347711531801 : Int) * 1851311723751 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G027082P04LogDown = q11EdgeS001G027082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G027082P04LogH0 : Rat := ((26323565778249484358764373898795976718771485338806034573190971616563683519524980480031822078482513530975883164623499993253716 : Rat) / 26011069133009136104286984192158992655111732256228458890601071083021672025942929198692414983707331365182061686722262815250055)
def q11EdgeS001G027082P04LogH1 : Rat := ((2584682312892157621722592707430299216390103601409371847956895561640268652137941195629638648983084061 : Rat) / 7589254216584958741662326062481407157785060092396503137078267212675880279778527379516807799252200055)
def q11EdgeS001G027082P04LogH2 : Rat := ((454337500440142440374954253962030846864400678878020790218738133775736623776 : Rat) / 2214318037810289403320925676462914490698942345668158281676494483341189150055)
def q11EdgeS001G027082P04LogH3 : Rat := ((18980279266163046295211326222718051700390891227953 : Rat) / 129214392683194967805528014645081622688777725220011)
def q11EdgeS001G027082P04LogH4 : Rat := ((4309892874178163202371380 : Rat) / 37700906083476888312610011)
def q11EdgeS001G027082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082P04LogP1 : Rat := ((120903309347397834303601 : Rat) / 3427355098497898937510001)
def q11EdgeS001G027082P04LogP2 : Rat := ((14617610211152576534163398310250215692641567201 : Rat) / 11746762971199542527775274058643783880797975020001)
def q11EdgeS001G027082P04LogP3 : Rat := ((1767317449278661336904715211597984658612819245593534027494515077790801 : Rat) / 40260327960187080060380466844780263467253497193966514212299899697112530001)
def q11EdgeS001G027082P04LogP4 : Rat := ((213674528285192073128515042563524712399125188734824523820402153593633759846737044657398974401 : Rat) / 137986440301544704393860473863298311959728365316300057037786676594106914177791406900305596350040001)
def q11EdgeS001G027082P04LogP5 : Rat := ((25833957592923885713926711842934308449204151953547508734641988450567136323343440145173731743058082184759833461118001 : Rat) / 472928529691075201896126985311981684638395131931426525283655837873121309562598712703498454249224206639673848849495687550001)
def q11EdgeS001G027082P04LogP6 : Rat := ((3123410966524833687224393828351214116746830989490828486680722221773034460672397422887812447059451648081725653841819924333695964438720221601 : Rat) / 1620894007461821570771423394046511601774108794744579424565261911524399121973870049986968364617073529800820395637721025432813935659419282395125060001)
theorem q11EdgeS001G027082P04LogH6_exact : hsum (q11EdgeS001G027082P04LogY ^ 2) 6 0 = q11EdgeS001G027082P04LogH6 := by
  have hBridge1 : q11EdgeS001G027082P04LogY = N3.frac (-347711531801) (1851311723751) := rfl
  have hInt2 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347711531801 : Int) * (-347711531801 : Int) * (3427355098497898937510001 : Int) = (120903309347397834303601 : Int) * 1851311723751 * 1851311723751 := rfl
  have hBridge6 : (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) = N3.frac (120903309347397834303601) (3427355098497898937510001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P04LogY ^ 2) = (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) := pow_two q11EdgeS001G027082P04LogY
  have hBridge8 : (q11EdgeS001G027082P04LogY ^ 2) = N3.frac (120903309347397834303601) (3427355098497898937510001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G027082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G027082P04LogH5_exact : hsum (q11EdgeS001G027082P04LogY ^ 2) 5 1 = q11EdgeS001G027082P04LogH5 := by
  have hBridge1 : q11EdgeS001G027082P04LogY = N3.frac (-347711531801) (1851311723751) := rfl
  have hInt2 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347711531801 : Int) * (-347711531801 : Int) * (3427355098497898937510001 : Int) = (120903309347397834303601 : Int) * 1851311723751 * 1851311723751 := rfl
  have hBridge6 : (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) = N3.frac (120903309347397834303601) (3427355098497898937510001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P04LogY ^ 2) = (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) := pow_two q11EdgeS001G027082P04LogY
  have hBridge8 : (q11EdgeS001G027082P04LogY ^ 2) = N3.frac (120903309347397834303601) (3427355098497898937510001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120903309347397834303601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3427355098497898937510001 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G027082P04LogY ^ 2) * q11EdgeS001G027082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082P04LogY ^ 2) * q11EdgeS001G027082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082P04LogY ^ 2) * q11EdgeS001G027082P04LogH6)) = q11EdgeS001G027082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P04LogY ^ 2) 5 0 q11EdgeS001G027082P04LogH6 q11EdgeS001G027082P04LogH5 q11EdgeS001G027082P04LogH6_exact hBridge32
theorem q11EdgeS001G027082P04LogH4_exact : hsum (q11EdgeS001G027082P04LogY ^ 2) 4 2 = q11EdgeS001G027082P04LogH4 := by
  have hBridge1 : q11EdgeS001G027082P04LogY = N3.frac (-347711531801) (1851311723751) := rfl
  have hInt2 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347711531801 : Int) * (-347711531801 : Int) * (3427355098497898937510001 : Int) = (120903309347397834303601 : Int) * 1851311723751 * 1851311723751 := rfl
  have hBridge6 : (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) = N3.frac (120903309347397834303601) (3427355098497898937510001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P04LogY ^ 2) = (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) := pow_two q11EdgeS001G027082P04LogY
  have hBridge8 : (q11EdgeS001G027082P04LogY ^ 2) = N3.frac (120903309347397834303601) (3427355098497898937510001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P04LogH4 = N3.frac (4309892874178163202371380) (37700906083476888312610011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37700906083476888312610011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120903309347397834303601 : Int) * (1 : Int) * (37700906083476888312610011 : Int) = (120903309347397834303601 : Int) * 3427355098497898937510001 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G027082P04LogY ^ 2) * q11EdgeS001G027082P04LogH5) = N3.frac (120903309347397834303601) (37700906083476888312610011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37700906083476888312610011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37700906083476888312610011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37700906083476888312610011 + (120903309347397834303601 : Int) * 9) * (37700906083476888312610011 : Int) = (4309892874178163202371380 : Int) * 9 * 37700906083476888312610011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082P04LogY ^ 2) * q11EdgeS001G027082P04LogH5)) = N3.frac (4309892874178163202371380) (37700906083476888312610011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37700906083476888312610011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37700906083476888312610011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4309892874178163202371380 : Int) * 37700906083476888312610011 = (4309892874178163202371380 : Int) * 37700906083476888312610011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082P04LogY ^ 2) * q11EdgeS001G027082P04LogH5)) = q11EdgeS001G027082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P04LogY ^ 2) 4 1 q11EdgeS001G027082P04LogH5 q11EdgeS001G027082P04LogH4 q11EdgeS001G027082P04LogH5_exact hBridge32
theorem q11EdgeS001G027082P04LogH3_exact : hsum (q11EdgeS001G027082P04LogY ^ 2) 3 3 = q11EdgeS001G027082P04LogH3 := by
  have hBridge1 : q11EdgeS001G027082P04LogY = N3.frac (-347711531801) (1851311723751) := rfl
  have hInt2 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347711531801 : Int) * (-347711531801 : Int) * (3427355098497898937510001 : Int) = (120903309347397834303601 : Int) * 1851311723751 * 1851311723751 := rfl
  have hBridge6 : (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) = N3.frac (120903309347397834303601) (3427355098497898937510001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P04LogY ^ 2) = (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) := pow_two q11EdgeS001G027082P04LogY
  have hBridge8 : (q11EdgeS001G027082P04LogY ^ 2) = N3.frac (120903309347397834303601) (3427355098497898937510001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P04LogH3 = N3.frac (18980279266163046295211326222718051700390891227953) (129214392683194967805528014645081622688777725220011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P04LogH4 = N3.frac (4309892874178163202371380) (37700906083476888312610011) := rfl
  have hInt19 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37700906083476888312610011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129214392683194967805528014645081622688777725220011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120903309347397834303601 : Int) * (4309892874178163202371380 : Int) * (129214392683194967805528014645081622688777725220011 : Int) = (521080311420908037278752701992105601994073339380 : Int) * 3427355098497898937510001 * 37700906083476888312610011 := rfl
  have hBridge23 : ((q11EdgeS001G027082P04LogY ^ 2) * q11EdgeS001G027082P04LogH4) = N3.frac (521080311420908037278752701992105601994073339380) (129214392683194967805528014645081622688777725220011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129214392683194967805528014645081622688777725220011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (129214392683194967805528014645081622688777725220011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129214392683194967805528014645081622688777725220011 + (521080311420908037278752701992105601994073339380 : Int) * 7) * (129214392683194967805528014645081622688777725220011 : Int) = (18980279266163046295211326222718051700390891227953 : Int) * 7 * 129214392683194967805528014645081622688777725220011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082P04LogY ^ 2) * q11EdgeS001G027082P04LogH4)) = N3.frac (18980279266163046295211326222718051700390891227953) (129214392683194967805528014645081622688777725220011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (129214392683194967805528014645081622688777725220011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129214392683194967805528014645081622688777725220011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18980279266163046295211326222718051700390891227953 : Int) * 129214392683194967805528014645081622688777725220011 = (18980279266163046295211326222718051700390891227953 : Int) * 129214392683194967805528014645081622688777725220011 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082P04LogY ^ 2) * q11EdgeS001G027082P04LogH4)) = q11EdgeS001G027082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P04LogY ^ 2) 3 2 q11EdgeS001G027082P04LogH4 q11EdgeS001G027082P04LogH3 q11EdgeS001G027082P04LogH4_exact hBridge32
theorem q11EdgeS001G027082P04LogH2_exact : hsum (q11EdgeS001G027082P04LogY ^ 2) 2 4 = q11EdgeS001G027082P04LogH2 := by
  have hBridge1 : q11EdgeS001G027082P04LogY = N3.frac (-347711531801) (1851311723751) := rfl
  have hInt2 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347711531801 : Int) * (-347711531801 : Int) * (3427355098497898937510001 : Int) = (120903309347397834303601 : Int) * 1851311723751 * 1851311723751 := rfl
  have hBridge6 : (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) = N3.frac (120903309347397834303601) (3427355098497898937510001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P04LogY ^ 2) = (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) := pow_two q11EdgeS001G027082P04LogY
  have hBridge8 : (q11EdgeS001G027082P04LogY ^ 2) = N3.frac (120903309347397834303601) (3427355098497898937510001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P04LogH2 = N3.frac (454337500440142440374954253962030846864400678878020790218738133775736623776) (2214318037810289403320925676462914490698942345668158281676494483341189150055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P04LogH3 = N3.frac (18980279266163046295211326222718051700390891227953) (129214392683194967805528014645081622688777725220011) := rfl
  have hInt19 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (129214392683194967805528014645081622688777725220011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (442863607562057880664185135292582898139788469133631656335298896668237830011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120903309347397834303601 : Int) * (18980279266163046295211326222718051700390891227953 : Int) * (442863607562057880664185135292582898139788469133631656335298896668237830011 : Int) = (2294778575616911942153823733889589744922441948877826776687847421499758753 : Int) * 3427355098497898937510001 * 129214392683194967805528014645081622688777725220011 := rfl
  have hBridge23 : ((q11EdgeS001G027082P04LogY ^ 2) * q11EdgeS001G027082P04LogH3) = N3.frac (2294778575616911942153823733889589744922441948877826776687847421499758753) (442863607562057880664185135292582898139788469133631656335298896668237830011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (442863607562057880664185135292582898139788469133631656335298896668237830011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2214318037810289403320925676462914490698942345668158281676494483341189150055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 442863607562057880664185135292582898139788469133631656335298896668237830011 + (2294778575616911942153823733889589744922441948877826776687847421499758753 : Int) * 5) * (2214318037810289403320925676462914490698942345668158281676494483341189150055 : Int) = (454337500440142440374954253962030846864400678878020790218738133775736623776 : Int) * 5 * 442863607562057880664185135292582898139788469133631656335298896668237830011 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082P04LogY ^ 2) * q11EdgeS001G027082P04LogH3)) = N3.frac (454337500440142440374954253962030846864400678878020790218738133775736623776) (2214318037810289403320925676462914490698942345668158281676494483341189150055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2214318037810289403320925676462914490698942345668158281676494483341189150055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2214318037810289403320925676462914490698942345668158281676494483341189150055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (454337500440142440374954253962030846864400678878020790218738133775736623776 : Int) * 2214318037810289403320925676462914490698942345668158281676494483341189150055 = (454337500440142440374954253962030846864400678878020790218738133775736623776 : Int) * 2214318037810289403320925676462914490698942345668158281676494483341189150055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082P04LogY ^ 2) * q11EdgeS001G027082P04LogH3)) = q11EdgeS001G027082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P04LogY ^ 2) 2 3 q11EdgeS001G027082P04LogH3 q11EdgeS001G027082P04LogH2 q11EdgeS001G027082P04LogH3_exact hBridge32
theorem q11EdgeS001G027082P04LogH1_exact : hsum (q11EdgeS001G027082P04LogY ^ 2) 1 5 = q11EdgeS001G027082P04LogH1 := by
  have hBridge1 : q11EdgeS001G027082P04LogY = N3.frac (-347711531801) (1851311723751) := rfl
  have hInt2 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347711531801 : Int) * (-347711531801 : Int) * (3427355098497898937510001 : Int) = (120903309347397834303601 : Int) * 1851311723751 * 1851311723751 := rfl
  have hBridge6 : (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) = N3.frac (120903309347397834303601) (3427355098497898937510001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P04LogY ^ 2) = (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) := pow_two q11EdgeS001G027082P04LogY
  have hBridge8 : (q11EdgeS001G027082P04LogY ^ 2) = N3.frac (120903309347397834303601) (3427355098497898937510001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P04LogH1 = N3.frac (2584682312892157621722592707430299216390103601409371847956895561640268652137941195629638648983084061) (7589254216584958741662326062481407157785060092396503137078267212675880279778527379516807799252200055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P04LogH2 = N3.frac (454337500440142440374954253962030846864400678878020790218738133775736623776) (2214318037810289403320925676462914490698942345668158281676494483341189150055) := rfl
  have hInt19 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2214318037810289403320925676462914490698942345668158281676494483341189150055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7589254216584958741662326062481407157785060092396503137078267212675880279778527379516807799252200055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120903309347397834303601 : Int) * (454337500440142440374954253962030846864400678878020790218738133775736623776 : Int) * (7589254216584958741662326062481407157785060092396503137078267212675880279778527379516807799252200055 : Int) = (54930907363838041168484019936496830461750237277204135597473157414975225545098735790702715899017376 : Int) * 3427355098497898937510001 * 2214318037810289403320925676462914490698942345668158281676494483341189150055 := rfl
  have hBridge23 : ((q11EdgeS001G027082P04LogY ^ 2) * q11EdgeS001G027082P04LogH2) = N3.frac (54930907363838041168484019936496830461750237277204135597473157414975225545098735790702715899017376) (7589254216584958741662326062481407157785060092396503137078267212675880279778527379516807799252200055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7589254216584958741662326062481407157785060092396503137078267212675880279778527379516807799252200055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7589254216584958741662326062481407157785060092396503137078267212675880279778527379516807799252200055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7589254216584958741662326062481407157785060092396503137078267212675880279778527379516807799252200055 + (54930907363838041168484019936496830461750237277204135597473157414975225545098735790702715899017376 : Int) * 3) * (7589254216584958741662326062481407157785060092396503137078267212675880279778527379516807799252200055 : Int) = (2584682312892157621722592707430299216390103601409371847956895561640268652137941195629638648983084061 : Int) * 3 * 7589254216584958741662326062481407157785060092396503137078267212675880279778527379516807799252200055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082P04LogY ^ 2) * q11EdgeS001G027082P04LogH2)) = N3.frac (2584682312892157621722592707430299216390103601409371847956895561640268652137941195629638648983084061) (7589254216584958741662326062481407157785060092396503137078267212675880279778527379516807799252200055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7589254216584958741662326062481407157785060092396503137078267212675880279778527379516807799252200055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7589254216584958741662326062481407157785060092396503137078267212675880279778527379516807799252200055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2584682312892157621722592707430299216390103601409371847956895561640268652137941195629638648983084061 : Int) * 7589254216584958741662326062481407157785060092396503137078267212675880279778527379516807799252200055 = (2584682312892157621722592707430299216390103601409371847956895561640268652137941195629638648983084061 : Int) * 7589254216584958741662326062481407157785060092396503137078267212675880279778527379516807799252200055 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082P04LogY ^ 2) * q11EdgeS001G027082P04LogH2)) = q11EdgeS001G027082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P04LogY ^ 2) 1 4 q11EdgeS001G027082P04LogH2 q11EdgeS001G027082P04LogH1 q11EdgeS001G027082P04LogH2_exact hBridge32
theorem q11EdgeS001G027082P04LogH0_exact : hsum (q11EdgeS001G027082P04LogY ^ 2) 0 6 = q11EdgeS001G027082P04LogH0 := by
  have hBridge1 : q11EdgeS001G027082P04LogY = N3.frac (-347711531801) (1851311723751) := rfl
  have hInt2 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347711531801 : Int) * (-347711531801 : Int) * (3427355098497898937510001 : Int) = (120903309347397834303601 : Int) * 1851311723751 * 1851311723751 := rfl
  have hBridge6 : (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) = N3.frac (120903309347397834303601) (3427355098497898937510001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P04LogY ^ 2) = (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) := pow_two q11EdgeS001G027082P04LogY
  have hBridge8 : (q11EdgeS001G027082P04LogY ^ 2) = N3.frac (120903309347397834303601) (3427355098497898937510001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P04LogH0 = N3.frac (26323565778249484358764373898795976718771485338806034573190971616563683519524980480031822078482513530975883164623499993253716) (26011069133009136104286984192158992655111732256228458890601071083021672025942929198692414983707331365182061686722262815250055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P04LogH1 = N3.frac (2584682312892157621722592707430299216390103601409371847956895561640268652137941195629638648983084061) (7589254216584958741662326062481407157785060092396503137078267212675880279778527379516807799252200055) := rfl
  have hInt19 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7589254216584958741662326062481407157785060092396503137078267212675880279778527379516807799252200055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26011069133009136104286984192158992655111732256228458890601071083021672025942929198692414983707331365182061686722262815250055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120903309347397834303601 : Int) * (2584682312892157621722592707430299216390103601409371847956895561640268652137941195629638648983084061 : Int) * (26011069133009136104286984192158992655111732256228458890601071083021672025942929198692414983707331365182061686722262815250055 : Int) = (312496645240348254477389706636984063659753082577575682589900533542011493582051281339407094775182165793821477901237178003661 : Int) * 3427355098497898937510001 * 7589254216584958741662326062481407157785060092396503137078267212675880279778527379516807799252200055 := rfl
  have hBridge23 : ((q11EdgeS001G027082P04LogY ^ 2) * q11EdgeS001G027082P04LogH1) = N3.frac (312496645240348254477389706636984063659753082577575682589900533542011493582051281339407094775182165793821477901237178003661) (26011069133009136104286984192158992655111732256228458890601071083021672025942929198692414983707331365182061686722262815250055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26011069133009136104286984192158992655111732256228458890601071083021672025942929198692414983707331365182061686722262815250055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26011069133009136104286984192158992655111732256228458890601071083021672025942929198692414983707331365182061686722262815250055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26011069133009136104286984192158992655111732256228458890601071083021672025942929198692414983707331365182061686722262815250055 + (312496645240348254477389706636984063659753082577575682589900533542011493582051281339407094775182165793821477901237178003661 : Int) * 1) * (26011069133009136104286984192158992655111732256228458890601071083021672025942929198692414983707331365182061686722262815250055 : Int) = (26323565778249484358764373898795976718771485338806034573190971616563683519524980480031822078482513530975883164623499993253716 : Int) * 1 * 26011069133009136104286984192158992655111732256228458890601071083021672025942929198692414983707331365182061686722262815250055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082P04LogY ^ 2) * q11EdgeS001G027082P04LogH1)) = N3.frac (26323565778249484358764373898795976718771485338806034573190971616563683519524980480031822078482513530975883164623499993253716) (26011069133009136104286984192158992655111732256228458890601071083021672025942929198692414983707331365182061686722262815250055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26011069133009136104286984192158992655111732256228458890601071083021672025942929198692414983707331365182061686722262815250055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26011069133009136104286984192158992655111732256228458890601071083021672025942929198692414983707331365182061686722262815250055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26323565778249484358764373898795976718771485338806034573190971616563683519524980480031822078482513530975883164623499993253716 : Int) * 26011069133009136104286984192158992655111732256228458890601071083021672025942929198692414983707331365182061686722262815250055 = (26323565778249484358764373898795976718771485338806034573190971616563683519524980480031822078482513530975883164623499993253716 : Int) * 26011069133009136104286984192158992655111732256228458890601071083021672025942929198692414983707331365182061686722262815250055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082P04LogY ^ 2) * q11EdgeS001G027082P04LogH1)) = q11EdgeS001G027082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P04LogY ^ 2) 0 5 q11EdgeS001G027082P04LogH1 q11EdgeS001G027082P04LogH0 q11EdgeS001G027082P04LogH1_exact hBridge32
theorem q11EdgeS001G027082P04LogP0_exact : (q11EdgeS001G027082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G027082P04LogP0 := by
  have hBridge1 : q11EdgeS001G027082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G027082P04LogP1_exact : (q11EdgeS001G027082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G027082P04LogP1 := by
  have hBridge1 : q11EdgeS001G027082P04LogP1 = N3.frac (120903309347397834303601) (3427355098497898937510001) := rfl
  have hBridge2 : q11EdgeS001G027082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082P04LogY = N3.frac (-347711531801) (1851311723751) := rfl
  have hInt4 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347711531801 : Int) * (-347711531801 : Int) * (3427355098497898937510001 : Int) = (120903309347397834303601 : Int) * 1851311723751 * 1851311723751 := rfl
  have hBridge8 : (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) = N3.frac (120903309347397834303601) (3427355098497898937510001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P04LogY ^ 2) = (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) := pow_two q11EdgeS001G027082P04LogY
  have hBridge10 : (q11EdgeS001G027082P04LogY ^ 2) = N3.frac (120903309347397834303601) (3427355098497898937510001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (120903309347397834303601 : Int) * (3427355098497898937510001 : Int) = (120903309347397834303601 : Int) * 1 * 3427355098497898937510001 := rfl
  have hBridge15 : (q11EdgeS001G027082P04LogP0 * (q11EdgeS001G027082P04LogY ^ 2)) = N3.frac (120903309347397834303601) (3427355098497898937510001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120903309347397834303601 : Int) * 3427355098497898937510001 = (120903309347397834303601 : Int) * 3427355098497898937510001 := rfl
  have hBridge19 : (q11EdgeS001G027082P04LogP0 * (q11EdgeS001G027082P04LogY ^ 2)) = q11EdgeS001G027082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P04LogY ^ 2) 0 q11EdgeS001G027082P04LogP0 q11EdgeS001G027082P04LogP1 q11EdgeS001G027082P04LogP0_exact hBridge19
theorem q11EdgeS001G027082P04LogP2_exact : (q11EdgeS001G027082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G027082P04LogP2 := by
  have hBridge1 : q11EdgeS001G027082P04LogP2 = N3.frac (14617610211152576534163398310250215692641567201) (11746762971199542527775274058643783880797975020001) := rfl
  have hBridge2 : q11EdgeS001G027082P04LogP1 = N3.frac (120903309347397834303601) (3427355098497898937510001) := rfl
  have hBridge3 : q11EdgeS001G027082P04LogY = N3.frac (-347711531801) (1851311723751) := rfl
  have hInt4 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347711531801 : Int) * (-347711531801 : Int) * (3427355098497898937510001 : Int) = (120903309347397834303601 : Int) * 1851311723751 * 1851311723751 := rfl
  have hBridge8 : (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) = N3.frac (120903309347397834303601) (3427355098497898937510001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P04LogY ^ 2) = (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) := pow_two q11EdgeS001G027082P04LogY
  have hBridge10 : (q11EdgeS001G027082P04LogY ^ 2) = N3.frac (120903309347397834303601) (3427355098497898937510001) := hBridge9.trans hBridge8
  have hInt11 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11746762971199542527775274058643783880797975020001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120903309347397834303601 : Int) * (120903309347397834303601 : Int) * (11746762971199542527775274058643783880797975020001 : Int) = (14617610211152576534163398310250215692641567201 : Int) * 3427355098497898937510001 * 3427355098497898937510001 := rfl
  have hBridge15 : (q11EdgeS001G027082P04LogP1 * (q11EdgeS001G027082P04LogY ^ 2)) = N3.frac (14617610211152576534163398310250215692641567201) (11746762971199542527775274058643783880797975020001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11746762971199542527775274058643783880797975020001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11746762971199542527775274058643783880797975020001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14617610211152576534163398310250215692641567201 : Int) * 11746762971199542527775274058643783880797975020001 = (14617610211152576534163398310250215692641567201 : Int) * 11746762971199542527775274058643783880797975020001 := rfl
  have hBridge19 : (q11EdgeS001G027082P04LogP1 * (q11EdgeS001G027082P04LogY ^ 2)) = q11EdgeS001G027082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P04LogY ^ 2) 1 q11EdgeS001G027082P04LogP1 q11EdgeS001G027082P04LogP2 q11EdgeS001G027082P04LogP1_exact hBridge19
theorem q11EdgeS001G027082P04LogP3_exact : (q11EdgeS001G027082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G027082P04LogP3 := by
  have hBridge1 : q11EdgeS001G027082P04LogP3 = N3.frac (1767317449278661336904715211597984658612819245593534027494515077790801) (40260327960187080060380466844780263467253497193966514212299899697112530001) := rfl
  have hBridge2 : q11EdgeS001G027082P04LogP2 = N3.frac (14617610211152576534163398310250215692641567201) (11746762971199542527775274058643783880797975020001) := rfl
  have hBridge3 : q11EdgeS001G027082P04LogY = N3.frac (-347711531801) (1851311723751) := rfl
  have hInt4 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347711531801 : Int) * (-347711531801 : Int) * (3427355098497898937510001 : Int) = (120903309347397834303601 : Int) * 1851311723751 * 1851311723751 := rfl
  have hBridge8 : (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) = N3.frac (120903309347397834303601) (3427355098497898937510001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P04LogY ^ 2) = (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) := pow_two q11EdgeS001G027082P04LogY
  have hBridge10 : (q11EdgeS001G027082P04LogY ^ 2) = N3.frac (120903309347397834303601) (3427355098497898937510001) := hBridge9.trans hBridge8
  have hInt11 : (11746762971199542527775274058643783880797975020001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40260327960187080060380466844780263467253497193966514212299899697112530001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14617610211152576534163398310250215692641567201 : Int) * (120903309347397834303601 : Int) * (40260327960187080060380466844780263467253497193966514212299899697112530001 : Int) = (1767317449278661336904715211597984658612819245593534027494515077790801 : Int) * 11746762971199542527775274058643783880797975020001 * 3427355098497898937510001 := rfl
  have hBridge15 : (q11EdgeS001G027082P04LogP2 * (q11EdgeS001G027082P04LogY ^ 2)) = N3.frac (1767317449278661336904715211597984658612819245593534027494515077790801) (40260327960187080060380466844780263467253497193966514212299899697112530001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40260327960187080060380466844780263467253497193966514212299899697112530001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40260327960187080060380466844780263467253497193966514212299899697112530001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1767317449278661336904715211597984658612819245593534027494515077790801 : Int) * 40260327960187080060380466844780263467253497193966514212299899697112530001 = (1767317449278661336904715211597984658612819245593534027494515077790801 : Int) * 40260327960187080060380466844780263467253497193966514212299899697112530001 := rfl
  have hBridge19 : (q11EdgeS001G027082P04LogP2 * (q11EdgeS001G027082P04LogY ^ 2)) = q11EdgeS001G027082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P04LogY ^ 2) 2 q11EdgeS001G027082P04LogP2 q11EdgeS001G027082P04LogP3 q11EdgeS001G027082P04LogP2_exact hBridge19
theorem q11EdgeS001G027082P04LogP4_exact : (q11EdgeS001G027082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G027082P04LogP4 := by
  have hBridge1 : q11EdgeS001G027082P04LogP4 = N3.frac (213674528285192073128515042563524712399125188734824523820402153593633759846737044657398974401) (137986440301544704393860473863298311959728365316300057037786676594106914177791406900305596350040001) := rfl
  have hBridge2 : q11EdgeS001G027082P04LogP3 = N3.frac (1767317449278661336904715211597984658612819245593534027494515077790801) (40260327960187080060380466844780263467253497193966514212299899697112530001) := rfl
  have hBridge3 : q11EdgeS001G027082P04LogY = N3.frac (-347711531801) (1851311723751) := rfl
  have hInt4 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347711531801 : Int) * (-347711531801 : Int) * (3427355098497898937510001 : Int) = (120903309347397834303601 : Int) * 1851311723751 * 1851311723751 := rfl
  have hBridge8 : (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) = N3.frac (120903309347397834303601) (3427355098497898937510001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P04LogY ^ 2) = (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) := pow_two q11EdgeS001G027082P04LogY
  have hBridge10 : (q11EdgeS001G027082P04LogY ^ 2) = N3.frac (120903309347397834303601) (3427355098497898937510001) := hBridge9.trans hBridge8
  have hInt11 : (40260327960187080060380466844780263467253497193966514212299899697112530001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (137986440301544704393860473863298311959728365316300057037786676594106914177791406900305596350040001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1767317449278661336904715211597984658612819245593534027494515077790801 : Int) * (120903309347397834303601 : Int) * (137986440301544704393860473863298311959728365316300057037786676594106914177791406900305596350040001 : Int) = (213674528285192073128515042563524712399125188734824523820402153593633759846737044657398974401 : Int) * 40260327960187080060380466844780263467253497193966514212299899697112530001 * 3427355098497898937510001 := rfl
  have hBridge15 : (q11EdgeS001G027082P04LogP3 * (q11EdgeS001G027082P04LogY ^ 2)) = N3.frac (213674528285192073128515042563524712399125188734824523820402153593633759846737044657398974401) (137986440301544704393860473863298311959728365316300057037786676594106914177791406900305596350040001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (137986440301544704393860473863298311959728365316300057037786676594106914177791406900305596350040001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (137986440301544704393860473863298311959728365316300057037786676594106914177791406900305596350040001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (213674528285192073128515042563524712399125188734824523820402153593633759846737044657398974401 : Int) * 137986440301544704393860473863298311959728365316300057037786676594106914177791406900305596350040001 = (213674528285192073128515042563524712399125188734824523820402153593633759846737044657398974401 : Int) * 137986440301544704393860473863298311959728365316300057037786676594106914177791406900305596350040001 := rfl
  have hBridge19 : (q11EdgeS001G027082P04LogP3 * (q11EdgeS001G027082P04LogY ^ 2)) = q11EdgeS001G027082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P04LogY ^ 2) 3 q11EdgeS001G027082P04LogP3 q11EdgeS001G027082P04LogP4 q11EdgeS001G027082P04LogP3_exact hBridge19
theorem q11EdgeS001G027082P04LogP5_exact : (q11EdgeS001G027082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G027082P04LogP5 := by
  have hBridge1 : q11EdgeS001G027082P04LogP5 = N3.frac (25833957592923885713926711842934308449204151953547508734641988450567136323343440145173731743058082184759833461118001) (472928529691075201896126985311981684638395131931426525283655837873121309562598712703498454249224206639673848849495687550001) := rfl
  have hBridge2 : q11EdgeS001G027082P04LogP4 = N3.frac (213674528285192073128515042563524712399125188734824523820402153593633759846737044657398974401) (137986440301544704393860473863298311959728365316300057037786676594106914177791406900305596350040001) := rfl
  have hBridge3 : q11EdgeS001G027082P04LogY = N3.frac (-347711531801) (1851311723751) := rfl
  have hInt4 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347711531801 : Int) * (-347711531801 : Int) * (3427355098497898937510001 : Int) = (120903309347397834303601 : Int) * 1851311723751 * 1851311723751 := rfl
  have hBridge8 : (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) = N3.frac (120903309347397834303601) (3427355098497898937510001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P04LogY ^ 2) = (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) := pow_two q11EdgeS001G027082P04LogY
  have hBridge10 : (q11EdgeS001G027082P04LogY ^ 2) = N3.frac (120903309347397834303601) (3427355098497898937510001) := hBridge9.trans hBridge8
  have hInt11 : (137986440301544704393860473863298311959728365316300057037786676594106914177791406900305596350040001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (472928529691075201896126985311981684638395131931426525283655837873121309562598712703498454249224206639673848849495687550001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213674528285192073128515042563524712399125188734824523820402153593633759846737044657398974401 : Int) * (120903309347397834303601 : Int) * (472928529691075201896126985311981684638395131931426525283655837873121309562598712703498454249224206639673848849495687550001 : Int) = (25833957592923885713926711842934308449204151953547508734641988450567136323343440145173731743058082184759833461118001 : Int) * 137986440301544704393860473863298311959728365316300057037786676594106914177791406900305596350040001 * 3427355098497898937510001 := rfl
  have hBridge15 : (q11EdgeS001G027082P04LogP4 * (q11EdgeS001G027082P04LogY ^ 2)) = N3.frac (25833957592923885713926711842934308449204151953547508734641988450567136323343440145173731743058082184759833461118001) (472928529691075201896126985311981684638395131931426525283655837873121309562598712703498454249224206639673848849495687550001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (472928529691075201896126985311981684638395131931426525283655837873121309562598712703498454249224206639673848849495687550001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (472928529691075201896126985311981684638395131931426525283655837873121309562598712703498454249224206639673848849495687550001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25833957592923885713926711842934308449204151953547508734641988450567136323343440145173731743058082184759833461118001 : Int) * 472928529691075201896126985311981684638395131931426525283655837873121309562598712703498454249224206639673848849495687550001 = (25833957592923885713926711842934308449204151953547508734641988450567136323343440145173731743058082184759833461118001 : Int) * 472928529691075201896126985311981684638395131931426525283655837873121309562598712703498454249224206639673848849495687550001 := rfl
  have hBridge19 : (q11EdgeS001G027082P04LogP4 * (q11EdgeS001G027082P04LogY ^ 2)) = q11EdgeS001G027082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P04LogY ^ 2) 4 q11EdgeS001G027082P04LogP4 q11EdgeS001G027082P04LogP5 q11EdgeS001G027082P04LogP4_exact hBridge19
theorem q11EdgeS001G027082P04LogP6_exact : (q11EdgeS001G027082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G027082P04LogP6 := by
  have hBridge1 : q11EdgeS001G027082P04LogP6 = N3.frac (3123410966524833687224393828351214116746830989490828486680722221773034460672397422887812447059451648081725653841819924333695964438720221601) (1620894007461821570771423394046511601774108794744579424565261911524399121973870049986968364617073529800820395637721025432813935659419282395125060001) := rfl
  have hBridge2 : q11EdgeS001G027082P04LogP5 = N3.frac (25833957592923885713926711842934308449204151953547508734641988450567136323343440145173731743058082184759833461118001) (472928529691075201896126985311981684638395131931426525283655837873121309562598712703498454249224206639673848849495687550001) := rfl
  have hBridge3 : q11EdgeS001G027082P04LogY = N3.frac (-347711531801) (1851311723751) := rfl
  have hInt4 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347711531801 : Int) * (-347711531801 : Int) * (3427355098497898937510001 : Int) = (120903309347397834303601 : Int) * 1851311723751 * 1851311723751 := rfl
  have hBridge8 : (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) = N3.frac (120903309347397834303601) (3427355098497898937510001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P04LogY ^ 2) = (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) := pow_two q11EdgeS001G027082P04LogY
  have hBridge10 : (q11EdgeS001G027082P04LogY ^ 2) = N3.frac (120903309347397834303601) (3427355098497898937510001) := hBridge9.trans hBridge8
  have hInt11 : (472928529691075201896126985311981684638395131931426525283655837873121309562598712703498454249224206639673848849495687550001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1620894007461821570771423394046511601774108794744579424565261911524399121973870049986968364617073529800820395637721025432813935659419282395125060001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25833957592923885713926711842934308449204151953547508734641988450567136323343440145173731743058082184759833461118001 : Int) * (120903309347397834303601 : Int) * (1620894007461821570771423394046511601774108794744579424565261911524399121973870049986968364617073529800820395637721025432813935659419282395125060001 : Int) = (3123410966524833687224393828351214116746830989490828486680722221773034460672397422887812447059451648081725653841819924333695964438720221601 : Int) * 472928529691075201896126985311981684638395131931426525283655837873121309562598712703498454249224206639673848849495687550001 * 3427355098497898937510001 := rfl
  have hBridge15 : (q11EdgeS001G027082P04LogP5 * (q11EdgeS001G027082P04LogY ^ 2)) = N3.frac (3123410966524833687224393828351214116746830989490828486680722221773034460672397422887812447059451648081725653841819924333695964438720221601) (1620894007461821570771423394046511601774108794744579424565261911524399121973870049986968364617073529800820395637721025432813935659419282395125060001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1620894007461821570771423394046511601774108794744579424565261911524399121973870049986968364617073529800820395637721025432813935659419282395125060001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1620894007461821570771423394046511601774108794744579424565261911524399121973870049986968364617073529800820395637721025432813935659419282395125060001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3123410966524833687224393828351214116746830989490828486680722221773034460672397422887812447059451648081725653841819924333695964438720221601 : Int) * 1620894007461821570771423394046511601774108794744579424565261911524399121973870049986968364617073529800820395637721025432813935659419282395125060001 = (3123410966524833687224393828351214116746830989490828486680722221773034460672397422887812447059451648081725653841819924333695964438720221601 : Int) * 1620894007461821570771423394046511601774108794744579424565261911524399121973870049986968364617073529800820395637721025432813935659419282395125060001 := rfl
  have hBridge19 : (q11EdgeS001G027082P04LogP5 * (q11EdgeS001G027082P04LogY ^ 2)) = q11EdgeS001G027082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P04LogY ^ 2) 5 q11EdgeS001G027082P04LogP5 q11EdgeS001G027082P04LogP6 q11EdgeS001G027082P04LogP5_exact hBridge19
def q11EdgeS001G027082P04LogPositive : QI := ⟨((276566601159 : Rat) / 274877906944), ((69141650393 : Rat) / 68719476736)⟩
theorem q11EdgeS001G027082P04LogPositive_exact : logPos q11EdgeS001G027082P04LogArgument q11EdgeS001G027082P04LogK = q11EdgeS001G027082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G027082P04LogArgument q11EdgeS001G027082P04LogK q11EdgeS001G027082P04LogDown q11EdgeS001G027082P04LogUp q11EdgeS001G027082P04LogY q11EdgeS001G027082P04LogH0 q11EdgeS001G027082P04LogP6 q11EdgeS001G027082P04LogPositive
    q11EdgeS001G027082P04LogDown_exact q11EdgeS001G027082P04LogUp_exact q11EdgeS001G027082P04LogY_exact q11EdgeS001G027082P04LogH0_exact q11EdgeS001G027082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P04LogDown = N3.frac (751800095975) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G027082P04LogUp = N3.frac (93975011997) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G027082P04LogY = N3.frac (-347711531801) (1851311723751) := rfl
  have hBridge7 : q11EdgeS001G027082P04LogH0 = N3.frac (26323565778249484358764373898795976718771485338806034573190971616563683519524980480031822078482513530975883164623499993253716) (26011069133009136104286984192158992655111732256228458890601071083021672025942929198692414983707331365182061686722262815250055) := rfl
  have hBridge8 : q11EdgeS001G027082P04LogP6 = N3.frac (3123410966524833687224393828351214116746830989490828486680722221773034460672397422887812447059451648081725653841819924333695964438720221601) (1620894007461821570771423394046511601774108794744579424565261911524399121973870049986968364617073529800820395637721025432813935659419282395125060001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (751800095975 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751800095974 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G027082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1851311723751 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1851311723750 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-347711531801 : Int) * 1 < (0 : Int) * 1851311723751 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347711531800 rfl
  have hBridge16 : q11EdgeS001G027082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G027082P04LogY) = N3.frac (347711531801) (1851311723751) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-347711531801) (1851311723751))
  have hInt18 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26011069133009136104286984192158992655111732256228458890601071083021672025942929198692414983707331365182061686722262815250055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48154597233237572854858905605579152910590649284781896634820910039195732068038580645981403958736240210171350685189806921687829372147556305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-347711531801 : Int) * (26323565778249484358764373898795976718771485338806034573190971616563683519524980480031822078482513530975883164623499993253716 : Int) * (48154597233237572854858905605579152910590649284781896634820910039195732068038580645981403958736240210171350685189806921687829372147556305 : Int) = (-9153007379219510894724350687977051614459966958036259749866797989298871620441009854596489148134246421448333597560044636096162756395422516 : Int) * 1851311723751 * 26011069133009136104286984192158992655111732256228458890601071083021672025942929198692414983707331365182061686722262815250055 := rfl
  have hBridge22 : (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogH0) = N3.frac (-9153007379219510894724350687977051614459966958036259749866797989298871620441009854596489148134246421448333597560044636096162756395422516) (48154597233237572854858905605579152910590649284781896634820910039195732068038580645981403958736240210171350685189806921687829372147556305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48154597233237572854858905605579152910590649284781896634820910039195732068038580645981403958736240210171350685189806921687829372147556305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48154597233237572854858905605579152910590649284781896634820910039195732068038580645981403958736240210171350685189806921687829372147556305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9153007379219510894724350687977051614459966958036259749866797989298871620441009854596489148134246421448333597560044636096162756395422516 : Int) * (48154597233237572854858905605579152910590649284781896634820910039195732068038580645981403958736240210171350685189806921687829372147556305 : Int) = (-18306014758439021789448701375954103228919933916072519499733595978597743240882019709192978296268492842896667195120089272192325512790845032 : Int) * 1 * 48154597233237572854858905605579152910590649284781896634820910039195732068038580645981403958736240210171350685189806921687829372147556305 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogH0)) = N3.frac (-18306014758439021789448701375954103228919933916072519499733595978597743240882019709192978296268492842896667195120089272192325512790845032) (48154597233237572854858905605579152910590649284781896634820910039195732068038580645981403958736240210171350685189806921687829372147556305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1620894007461821570771423394046511601774108794744579424565261911524399121973870049986968364617073529800820395637721025432813935659419282395125060001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3000780078971811148507238282444094304548845422520396384255442703219020590595956263821846938185939873500670874342027112511278078064093918550566422709668611783751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (347711531801 : Int) * (3123410966524833687224393828351214116746830989490828486680722221773034460672397422887812447059451648081725653841819924333695964438720221601 : Int) * (3000780078971811148507238282444094304548845422520396384255442703219020590595956263821846938185939873500670874342027112511278078064093918550566422709668611783751 : Int) = (1086046011614391855091560902069691322752175850268312506144320649749681846476359200351366042941036150669590810332777486443671338074799431448957878633401 : Int) * 1851311723751 * 1620894007461821570771423394046511601774108794744579424565261911524399121973870049986968364617073529800820395637721025432813935659419282395125060001 := rfl
  have hBridge32 : ((-q11EdgeS001G027082P04LogY) * q11EdgeS001G027082P04LogP6) = N3.frac (1086046011614391855091560902069691322752175850268312506144320649749681846476359200351366042941036150669590810332777486443671338074799431448957878633401) (3000780078971811148507238282444094304548845422520396384255442703219020590595956263821846938185939873500670874342027112511278078064093918550566422709668611783751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1851311723751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-347711531801 : Int) * (-347711531801 : Int) * (3427355098497898937510001 : Int) = (120903309347397834303601 : Int) * 1851311723751 * 1851311723751 := rfl
  have hBridge37 : (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) = N3.frac (120903309347397834303601) (3427355098497898937510001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G027082P04LogY ^ 2) = (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogY) := pow_two q11EdgeS001G027082P04LogY
  have hBridge39 : (q11EdgeS001G027082P04LogY ^ 2) = N3.frac (120903309347397834303601) (3427355098497898937510001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3427355098497898937510001 - (120903309347397834303601 : Int) * 1) * (3427355098497898937510001 : Int) = (3306451789150501103206400 : Int) * 1 * 3427355098497898937510001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G027082P04LogY ^ 2)) = N3.frac (3306451789150501103206400) (3427355098497898937510001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3000780078971811148507238282444094304548845422520396384255442703219020590595956263821846938185939873500670874342027112511278078064093918550566422709668611783751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3427355098497898937510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2894924621412002600655057775032521413865135144694177506592880441164696491842192753439059369322053463284795106988711145041446269355604789226651860546697455206400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3306451789150501103206400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1086046011614391855091560902069691322752175850268312506144320649749681846476359200351366042941036150669590810332777486443671338074799431448957878633401 : Int) * 3427355098497898937510001 * (2894924621412002600655057775032521413865135144694177506592880441164696491842192753439059369322053463284795106988711145041446269355604789226651860546697455206400 : Int) = (1086046011614391855091560902069691322752175850268312506144320649749681846476359200351366042941036150669590810332777486443671338074799431448957878633401 : Int) * 3000780078971811148507238282444094304548845422520396384255442703219020590595956263821846938185939873500670874342027112511278078064093918550566422709668611783751 * (3306451789150501103206400 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G027082P04LogY) * q11EdgeS001G027082P04LogP6) / ((1 : Rat) - (q11EdgeS001G027082P04LogY ^ 2))) = N3.frac (1086046011614391855091560902069691322752175850268312506144320649749681846476359200351366042941036150669590810332777486443671338074799431448957878633401) (2894924621412002600655057775032521413865135144694177506592880441164696491842192753439059369322053463284795106988711145041446269355604789226651860546697455206400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2894924621412002600655057775032521413865135144694177506592880441164696491842192753439059369322053463284795106988711145041446269355604789226651860546697455206400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1447462310706001300327528887516260706932567572347088753296440220582348245921096376719529684661026731642397553494355572520723134677802394613325930273348727603200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1086046011614391855091560902069691322752175850268312506144320649749681846476359200351366042941036150669590810332777486443671338074799431448957878633401 : Int) * (1447462310706001300327528887516260706932567572347088753296440220582348245921096376719529684661026731642397553494355572520723134677802394613325930273348727603200 : Int) = (1086046011614391855091560902069691322752175850268312506144320649749681846476359200351366042941036150669590810332777486443671338074799431448957878633401 : Int) * 1 * 2894924621412002600655057775032521413865135144694177506592880441164696491842192753439059369322053463284795106988711145041446269355604789226651860546697455206400 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G027082P04LogY) * q11EdgeS001G027082P04LogP6) / ((1 : Rat) - (q11EdgeS001G027082P04LogY ^ 2)))) = N3.frac (1086046011614391855091560902069691322752175850268312506144320649749681846476359200351366042941036150669590810332777486443671338074799431448957878633401) (1447462310706001300327528887516260706932567572347088753296440220582348245921096376719529684661026731642397553494355572520723134677802394613325930273348727603200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G027082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G027082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G027082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G027082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((93975011997 : Int) * 1099511627776 - (751800095975 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G027082P04LogUp - q11EdgeS001G027082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (751800095975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (751800095975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (751800095975 : Int) = (1 : Int) * 1099511627776 * (751800095975 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G027082P04LogUp - q11EdgeS001G027082P04LogDown) / q11EdgeS001G027082P04LogDown) = N3.frac (1) (751800095975) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (48154597233237572854858905605579152910590649284781896634820910039195732068038580645981403958736240210171350685189806921687829372147556305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1447462310706001300327528887516260706932567572347088753296440220582348245921096376719529684661026731642397553494355572520723134677802394613325930273348727603200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15922085417766014303602817762678867776258243295817976286260842426405830705132060143914826531271294048066373088437911297727954481455826340746585233006836003635200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-18306014758439021789448701375954103228919933916072519499733595978597743240882019709192978296268492842896667195120089272192325512790845032 : Int) * 1447462310706001300327528887516260706932567572347088753296440220582348245921096376719529684661026731642397553494355572520723134677802394613325930273348727603200 - (1086046011614391855091560902069691322752175850268312506144320649749681846476359200351366042941036150669590810332777486443671338074799431448957878633401 : Int) * 48154597233237572854858905605579152910590649284781896634820910039195732068038580645981403958736240210171350685189806921687829372147556305) * (15922085417766014303602817762678867776258243295817976286260842426405830705132060143914826531271294048066373088437911297727954481455826340746585233006836003635200 : Int) = (-6052795536972124313717345683201678284715995971462433994265100709568926774832235407884000773660472624966425744045079143114890791463767777069665847884346736027891 : Int) * 48154597233237572854858905605579152910590649284781896634820910039195732068038580645981403958736240210171350685189806921687829372147556305 * 1447462310706001300327528887516260706932567572347088753296440220582348245921096376719529684661026731642397553494355572520723134677802394613325930273348727603200 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082P04LogY) * q11EdgeS001G027082P04LogP6) / ((1 : Rat) - (q11EdgeS001G027082P04LogY ^ 2))))) = N3.frac (-6052795536972124313717345683201678284715995971462433994265100709568926774832235407884000773660472624966425744045079143114890791463767777069665847884346736027891) (15922085417766014303602817762678867776258243295817976286260842426405830705132060143914826531271294048066373088437911297727954481455826340746585233006836003635200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G027082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15922085417766014303602817762678867776258243295817976286260842426405830705132060143914826531271294048066373088437911297727954481455826340746585233006836003635200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (303689678530998502800041537526681285405316224972114110684601639297596563437119677427574663758684044801070653694875932650145616177670027556354241047035904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6052795536972124313717345683201678284715995971462433994265100709568926774832235407884000773660472624966425744045079143114890791463767777069665847884346736027891 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 15922085417766014303602817762678867776258243295817976286260842426405830705132060143914826531271294048066373088437911297727954481455826340746585233006836003635200) * (303689678530998502800041537526681285405316224972114110684601639297596563437119677427574663758684044801070653694875932650145616177670027556354241047035904000000000000000000000 : Int) = (305555375956461700566794537307420916456014884883997796164309994172065417473925599586526736856105196519140764586281013454862777979166561711603400952641428821961935274798881561 : Int) * 15922085417766014303602817762678867776258243295817976286260842426405830705132060143914826531271294048066373088437911297727954481455826340746585233006836003635200 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082P04LogY) * q11EdgeS001G027082P04LogP6) / ((1 : Rat) - (q11EdgeS001G027082P04LogY ^ 2))))) + ((q11EdgeS001G027082P04LogK : Rat) * L2.lo)) = N3.frac (305555375956461700566794537307420916456014884883997796164309994172065417473925599586526736856105196519140764586281013454862777979166561711603400952641428821961935274798881561) (303689678530998502800041537526681285405316224972114110684601639297596563437119677427574663758684044801070653694875932650145616177670027556354241047035904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (48154597233237572854858905605579152910590649284781896634820910039195732068038580645981403958736240210171350685189806921687829372147556305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1447462310706001300327528887516260706932567572347088753296440220582348245921096376719529684661026731642397553494355572520723134677802394613325930273348727603200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5307361805922004767867605920892955925419414431939325428753614142135276901710686714638275510423764682688791029479303765909318160485275446915528411002278667878400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-18306014758439021789448701375954103228919933916072519499733595978597743240882019709192978296268492842896667195120089272192325512790845032 : Int) * 1447462310706001300327528887516260706932567572347088753296440220582348245921096376719529684661026731642397553494355572520723134677802394613325930273348727603200 + (1086046011614391855091560902069691322752175850268312506144320649749681846476359200351366042941036150669590810332777486443671338074799431448957878633401 : Int) * 48154597233237572854858905605579152910590649284781896634820910039195732068038580645981403958736240210171350685189806921687829372147556305) * (5307361805922004767867605920892955925419414431939325428753614142135276901710686714638275510423764682688791029479303765909318160485275446915528411002278667878400 : Int) = (-2017598504359704019400241623729112813060928956971521762787408524797957493446411595134699455310139893421210143104693771931262029900999446474692785335757802031023 : Int) * 48154597233237572854858905605579152910590649284781896634820910039195732068038580645981403958736240210171350685189806921687829372147556305 * 1447462310706001300327528887516260706932567572347088753296440220582348245921096376719529684661026731642397553494355572520723134677802394613325930273348727603200 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P04LogY) * q11EdgeS001G027082P04LogP6) / ((1 : Rat) - (q11EdgeS001G027082P04LogY ^ 2))))) = N3.frac (-2017598504359704019400241623729112813060928956971521762787408524797957493446411595134699455310139893421210143104693771931262029900999446474692785335757802031023) (5307361805922004767867605920892955925419414431939325428753614142135276901710686714638275510423764682688791029479303765909318160485275446915528411002278667878400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5307361805922004767867605920892955925419414431939325428753614142135276901710686714638275510423764682688791029479303765909318160485275446915528411002278667878400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (751800095975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5307361805922004767867605920892955925419414431939325428753614142135276901710686714638275510423764682688791029479303765909318160485275446915528411002278667878400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2017598504359704019400241623729112813060928956971521762787408524797957493446411595134699455310139893421210143104693771931262029900999446474692785335757802031023 : Int) * 751800095975 + (1 : Int) * 5307361805922004767867605920892955925419414431939325428753614142135276901710686714638275510423764682688791029479303765909318160485275446915528411002278667878400) * (5307361805922004767867605920892955925419414431939325428753614142135276901710686714638275510423764682688791029479303765909318160485275446915528411002278667878400 : Int) = (-2017598504352644480788399662441090238835168921578997131722779821684079024721153227224299313631522338346584023930116752445428219561801028203986371507788313773999 : Int) * 5307361805922004767867605920892955925419414431939325428753614142135276901710686714638275510423764682688791029479303765909318160485275446915528411002278667878400 * 751800095975 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P04LogY) * q11EdgeS001G027082P04LogP6) / ((1 : Rat) - (q11EdgeS001G027082P04LogY ^ 2))))) + ((q11EdgeS001G027082P04LogUp - q11EdgeS001G027082P04LogDown) / q11EdgeS001G027082P04LogDown)) = N3.frac (-2017598504352644480788399662441090238835168921578997131722779821684079024721153227224299313631522338346584023930116752445428219561801028203986371507788313773999) (5307361805922004767867605920892955925419414431939325428753614142135276901710686714638275510423764682688791029479303765909318160485275446915528411002278667878400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G027082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5307361805922004767867605920892955925419414431939325428753614142135276901710686714638275510423764682688791029479303765909318160485275446915528411002278667878400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (101229892843666167600013845842227095135105408324038036894867213099198854479039892475858221252894681600356884564958644216715205392556675852118080349011968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2017598504352644480788399662441090238835168921578997131722779821684079024721153227224299313631522338346584023930116752445428219561801028203986371507788313773999 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 5307361805922004767867605920892955925419414431939325428753614142135276901710686714638275510423764682688791029479303765909318160485275446915528411002278667878400) * (101229892843666167600013845842227095135105408324038036894867213099198854479039892475858221252894681600356884564958644216715205392556675852118080349011968000000000000000000000 : Int) = (101851792137529564400102922466896370833758087405248921649860722564422028941461231782697089357106131601188854495102446696580559368574576986430327289516069989574846157082807373 : Int) * 5307361805922004767867605920892955925419414431939325428753614142135276901710686714638275510423764682688791029479303765909318160485275446915528411002278667878400 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P04LogY) * q11EdgeS001G027082P04LogP6) / ((1 : Rat) - (q11EdgeS001G027082P04LogY ^ 2))))) + ((q11EdgeS001G027082P04LogUp - q11EdgeS001G027082P04LogDown) / q11EdgeS001G027082P04LogDown)) + ((q11EdgeS001G027082P04LogK : Rat) * L2.hi)) = N3.frac (101851792137529564400102922466896370833758087405248921649860722564422028941461231782697089357106131601188854495102446696580559368574576986430327289516069989574846157082807373) (101229892843666167600013845842227095135105408324038036894867213099198854479039892475858221252894681600356884564958644216715205392556675852118080349011968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (303689678530998502800041537526681285405316224972114110684601639297596563437119677427574663758684044801070653694875932650145616177670027556354241047035904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1106266404636 : Int) * 303689678530998502800041537526681285405316224972114110684601639297596563437119677427574663758684044801070653694875932650145616177670027556354241047035904000000000000000000000 ≤ (305555375956461700566794537307420916456014884883997796164309994172065417473925599586526736856105196519140764586281013454862777979166561711603400952641428821961935274798881561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46505527896432978327954450536470984352877208040322774328841925101250026647696437035829143474451304698405312955256467858855711007160929281464808005758607905272136159341838336 rfl
  have hInt115 : (305555375956461700566794537307420916456014884883997796164309994172065417473925599586526736856105196519140764586281013454862777979166561711603400952641428821961935274798881561 : Int) * 1099511627776 < ((1106266404636 : Int)+1) * 303689678530998502800041537526681285405316224972114110684601639297596563437119677427574663758684044801070653694875932650145616177670027556354241047035904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257184150634565524472087086990210301052439016931791336355759714196346536789423240391745520284232740102665340739619464791289905170509098274889433041277296094727863840658161663 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082P04LogY) * q11EdgeS001G027082P04LogP6) / ((1 : Rat) - (q11EdgeS001G027082P04LogY ^ 2))))) + ((q11EdgeS001G027082P04LogK : Rat) * L2.lo))) = N3.frac (1106266404636) 1099511627776 := root129_rdn_cert (1106266404636 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (101229892843666167600013845842227095135105408324038036894867213099198854479039892475858221252894681600356884564958644216715205392556675852118080349011968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1106266406288 : Int)-1) * 101229892843666167600013845842227095135105408324038036894867213099198854479039892475858221252894681600356884564958644216715205392556675852118080349011968000000000000000000000 < (101851792137529564400102922466896370833758087405248921649860722564422028941461231782697089357106131601188854495102446696580559368574576986430327289516069989574846157082807373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57259472088232332189364842479964172778431337727982319181469682744085758012737699005162099491718038362807040836218519085282989307215616829663583034339632358895726311084392447 rfl
  have hInt119 : (101851792137529564400102922466896370833758087405248921649860722564422028941461231782697089357106131601188854495102446696580559368574576986430327289516069989574846157082807373 : Int) * 1099511627776 ≤ (1106266406288 : Int) * 101229892843666167600013845842227095135105408324038036894867213099198854479039892475858221252894681600356884564958644216715205392556675852118080349011968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43970420755433835410649003362262922356674070596055717713397530355113096466302193470696121761176643237549843728740125131432216085341059022454497314672335641104273688915607552 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P04LogY) * q11EdgeS001G027082P04LogP6) / ((1 : Rat) - (q11EdgeS001G027082P04LogY ^ 2))))) + ((q11EdgeS001G027082P04LogUp - q11EdgeS001G027082P04LogDown) / q11EdgeS001G027082P04LogDown)) + ((q11EdgeS001G027082P04LogK : Rat) * L2.hi))) = N3.frac (1106266406288) 1099511627776 := root129_rup_cert (1106266406288 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G027082P04LogPositive.lo = N3.frac (276566601159) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G027082P04LogPositive.hi = N3.frac (69141650393) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1106266404636 : Int) * 274877906944 = (276566601159 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082P04LogY) * q11EdgeS001G027082P04LogP6) / ((1 : Rat) - (q11EdgeS001G027082P04LogY ^ 2))))) + ((q11EdgeS001G027082P04LogK : Rat) * L2.lo))) = q11EdgeS001G027082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1106266406288 : Int) * 68719476736 = (69141650393 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G027082P04LogY * q11EdgeS001G027082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P04LogY) * q11EdgeS001G027082P04LogP6) / ((1 : Rat) - (q11EdgeS001G027082P04LogY ^ 2))))) + ((q11EdgeS001G027082P04LogUp - q11EdgeS001G027082P04LogDown) / q11EdgeS001G027082P04LogDown)) + ((q11EdgeS001G027082P04LogK : Rat) * L2.hi))) = q11EdgeS001G027082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G027082P04LogValue : QI := ⟨((276566601159 : Rat) / 274877906944), ((69141650393 : Rat) / 68719476736)⟩
theorem q11EdgeS001G027082P04LogValue_exact : logI q11EdgeS001G027082P04LogArgument = q11EdgeS001G027082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G027082P04LogArgument q11EdgeS001G027082P04LogK q11EdgeS001G027082P04LogPositive q11EdgeS001G027082P04LogValue q11EdgeS001G027082P04LogK_exact q11EdgeS001G027082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P04LogArgument = N3.frac (268529328639927552760051024832446374974441) (98181391841682553141533422393886025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98181391841682553141533422393886025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98181391841682553141533422393886024999999 rfl
  have hInt7 : (0 : Int) * 98181391841682553141533422393886025000000 < (268529328639927552760051024832446374974441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268529328639927552760051024832446374974440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G027082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082P04LogPositive.lo = N3.frac (276566601159) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G027082P04LogPositive.hi = N3.frac (69141650393) (68719476736) := rfl
  have hBridge11 : q11EdgeS001G027082P04LogValue.lo = N3.frac (276566601159) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G027082P04LogValue.hi = N3.frac (69141650393) (68719476736) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (276566601159 : Int) * 274877906944 = (276566601159 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G027082P04LogPositive.lo = q11EdgeS001G027082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (69141650393 : Int) * 68719476736 = (69141650393 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS001G027082P04LogPositive.hi = q11EdgeS001G027082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G027082P04AtanMagnitude : Rat := ((516869641816757952979 : Rat) / 37082367887500000000)
def q11EdgeS001G027082P04AtanReduced : Rat := ((37082367887500000000 : Rat) / 516869641816757952979)
def q11EdgeS001G027082P04AtanRatio : Rat := ((37082367887500000000 : Rat) / 516869641816757952979)
def q11EdgeS001G027082P04AtanDown : Rat := ((39441758017 : Rat) / 549755813888)
def q11EdgeS001G027082P04AtanUp : Rat := ((78883516035 : Rat) / 1099511627776)
def q11EdgeS001G027082P04AtanIndex : Nat := 0
theorem q11EdgeS001G027082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G027082P04AtanArgument = q11EdgeS001G027082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G027082P04AtanArgument = N3.frac (516869641816757952979) (37082367887500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt5 : (0 : Int) * 37082367887500000000 ≤ (516869641816757952979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 516869641816757952979 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G027082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G027082P04AtanMagnitude = N3.frac (516869641816757952979) (37082367887500000000) := rfl
  have hInt8 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (516869641816757952979 : Int) * 37082367887500000000 = (516869641816757952979 : Int) * 37082367887500000000 := rfl
  have hBridge11 : q11EdgeS001G027082P04AtanArgument = q11EdgeS001G027082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G027082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G027082P04AtanMagnitude = q11EdgeS001G027082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G027082P04AtanMagnitude = N3.frac (516869641816757952979) (37082367887500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt5 : (1 : Int) * 37082367887500000000 < (516869641816757952979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479787273929257952978 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G027082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (516869641816757952979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (516869641816757952979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 37082367887500000000 * (516869641816757952979 : Int) = (37082367887500000000 : Int) * 1 * (516869641816757952979 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G027082P04AtanMagnitude) = N3.frac (37082367887500000000) (516869641816757952979) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G027082P04AtanReduced = N3.frac (37082367887500000000) (516869641816757952979) := rfl
  have hInt14 : (516869641816757952979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (516869641816757952979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (37082367887500000000 : Int) * 516869641816757952979 = (37082367887500000000 : Int) * 516869641816757952979 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G027082P04AtanMagnitude) = q11EdgeS001G027082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G027082P04AtanIndex_exact : atIdx q11EdgeS001G027082P04AtanReduced = q11EdgeS001G027082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G027082P04AtanReduced = N3.frac (37082367887500000000) (516869641816757952979) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (516869641816757952979 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 516869641816757952978 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (37082367887500000000 : Int) * 8 < (1 : Int) * 516869641816757952979 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220210698716757952978 rfl
  have hBridge13 : q11EdgeS001G027082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G027082P04AtanIndex]
theorem q11EdgeS001G027082P04AtanRatio_exact : (q11EdgeS001G027082P04AtanReduced - (q11EdgeS001G027082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G027082P04AtanReduced * ((q11EdgeS001G027082P04AtanIndex : Rat) / 4)) = q11EdgeS001G027082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G027082P04AtanReduced = N3.frac (37082367887500000000) (516869641816757952979) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G027082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G027082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G027082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G027082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (516869641816757952979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (516869641816757952979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((37082367887500000000 : Int) * 1 - (0 : Int) * 516869641816757952979) * (516869641816757952979 : Int) = (37082367887500000000 : Int) * 516869641816757952979 * 1 := rfl
  have hBridge16 : (q11EdgeS001G027082P04AtanReduced - ((q11EdgeS001G027082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (37082367887500000000) (516869641816757952979) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (516869641816757952979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37082367887500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 516869641816757952979 * 1 := rfl
  have hBridge22 : (q11EdgeS001G027082P04AtanReduced * ((q11EdgeS001G027082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G027082P04AtanReduced * ((q11EdgeS001G027082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (516869641816757952979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (516869641816757952979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (37082367887500000000 : Int) * 1 * (516869641816757952979 : Int) = (37082367887500000000 : Int) * 516869641816757952979 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082P04AtanReduced - ((q11EdgeS001G027082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082P04AtanReduced * ((q11EdgeS001G027082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (37082367887500000000) (516869641816757952979) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G027082P04AtanRatio = N3.frac (37082367887500000000) (516869641816757952979) := rfl
  have hInt35 : (516869641816757952979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (516869641816757952979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (37082367887500000000 : Int) * 516869641816757952979 = (37082367887500000000 : Int) * 516869641816757952979 := rfl
  have hBridge38 : ((q11EdgeS001G027082P04AtanReduced - ((q11EdgeS001G027082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082P04AtanReduced * ((q11EdgeS001G027082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G027082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G027082P04AtanDown_exact : rdn q11EdgeS001G027082P04AtanRatio = q11EdgeS001G027082P04AtanDown := by
  have hBridge1 : q11EdgeS001G027082P04AtanRatio = N3.frac (37082367887500000000) (516869641816757952979) := rfl
  have hInt2 : 0 < (516869641816757952979 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (78883516034 : Int) * 516869641816757952979 ≤ (37082367887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33532569484035434714 rfl
  have hInt4 : (37082367887500000000 : Int) * 1099511627776 < ((78883516034 : Int)+1) * 516869641816757952979 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 483337072332722518264 rfl
  have hBridge5 : (rdn q11EdgeS001G027082P04AtanRatio) = N3.frac (78883516034) 1099511627776 := root129_rdn_cert (78883516034 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082P04AtanDown = N3.frac (39441758017) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78883516034 : Int) * 549755813888 = (39441758017 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G027082P04AtanRatio) = q11EdgeS001G027082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G027082P04AtanUp_exact : rup q11EdgeS001G027082P04AtanRatio = q11EdgeS001G027082P04AtanUp := by
  have hBridge1 : q11EdgeS001G027082P04AtanRatio = N3.frac (37082367887500000000) (516869641816757952979) := rfl
  have hInt2 : 0 < (516869641816757952979 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((78883516035 : Int)-1) * 516869641816757952979 < (37082367887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33532569484035434713 rfl
  have hInt4 : (37082367887500000000 : Int) * 1099511627776 ≤ (78883516035 : Int) * 516869641816757952979 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 483337072332722518265 rfl
  have hBridge5 : (rup q11EdgeS001G027082P04AtanRatio) = N3.frac (78883516035) 1099511627776 := root129_rup_cert (78883516035 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082P04AtanUp = N3.frac (78883516035) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78883516035 : Int) * 1099511627776 = (78883516035 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G027082P04AtanRatio) = q11EdgeS001G027082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G027082P04AtanH0 : Rat := ((8722843245568275206475150876075891090611478968173894161433865032360630846471994388480050120285202776431755290079017122117 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G027082P04AtanH1 : Rat := ((9607319566086095710102218624425437476578287473728272444082182994762764644317963039378721082384187 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G027082P04AtanH2 : Rat := ((19061582143225865105713691064292347579532440177327274979653093654401108037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G027082P04AtanH3 : Rat := ((9006990981495522080642202827982654966446183809855 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G027082P04AtanH4 : Rat := ((3310545133460985976491383 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G027082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082P04AtanP1 : Rat := ((1555652275471583772289 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G027082P04AtanP2 : Rat := ((2420054002179916361651320869236323404299521 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G027082P04AtanP3 : Rat := ((3764762515255300042803696854084505889348310506681021594815773569 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G027082P04AtanP4 : Rat := ((5856661373467030626111486693552815159379570792010247035888815459427212860668680829441 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G027082P04AtanP5 : Rat := ((9110928592300517294523866835690813173762981199630055379590358135240342243948957021624290092820124191160449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G027082P04AtanP6 : Rat := ((14173436796271413287515684951217114274882527431731807924939857288320594992526940197623903314380304231805051497272384487878997761 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G027082P04AtanH6_exact : hsum (-q11EdgeS001G027082P04AtanDown ^ 2) 6 0 = q11EdgeS001G027082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G027082P04AtanDown = N3.frac (39441758017) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39441758017 : Int) * (39441758017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1555652275471583772289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanDown) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P04AtanDown ^ 2) = (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanDown) := pow_two q11EdgeS001G027082P04AtanDown
  have hBridge8 : (q11EdgeS001G027082P04AtanDown ^ 2) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P04AtanDown ^ 2)) = N3.frac (-1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G027082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G027082P04AtanH5_exact : hsum (-q11EdgeS001G027082P04AtanDown ^ 2) 5 1 = q11EdgeS001G027082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G027082P04AtanDown = N3.frac (39441758017) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39441758017 : Int) * (39441758017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1555652275471583772289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanDown) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P04AtanDown ^ 2) = (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanDown) := pow_two q11EdgeS001G027082P04AtanDown
  have hBridge8 : (q11EdgeS001G027082P04AtanDown ^ 2) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P04AtanDown ^ 2)) = N3.frac (-1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1555652275471583772289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P04AtanDown ^ 2)) * q11EdgeS001G027082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082P04AtanDown ^ 2)) * q11EdgeS001G027082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082P04AtanDown ^ 2)) * q11EdgeS001G027082P04AtanH6)) = q11EdgeS001G027082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P04AtanDown ^ 2) 5 0 q11EdgeS001G027082P04AtanH6 q11EdgeS001G027082P04AtanH5 q11EdgeS001G027082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e8b7a1c1501f2ed8 : q11EdgeS001G027082P04AtanH4 = N3.frac (3310545133460985976491383) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G027082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P04AtanH4_exact : hsum (-q11EdgeS001G027082P04AtanDown ^ 2) 4 2 = q11EdgeS001G027082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G027082P04AtanDown = N3.frac (39441758017) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39441758017 : Int) * (39441758017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1555652275471583772289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanDown) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P04AtanDown ^ 2) = (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanDown) := pow_two q11EdgeS001G027082P04AtanDown
  have hBridge8 : (q11EdgeS001G027082P04AtanDown ^ 2) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P04AtanDown ^ 2)) = N3.frac (-1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P04AtanH4 = N3.frac (3310545133460985976491383) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e8b7a1c1501f2ed8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1555652275471583772289 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1555652275471583772289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P04AtanDown ^ 2)) * q11EdgeS001G027082P04AtanH5) = N3.frac (-1555652275471583772289) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1555652275471583772289 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3310545133460985976491383 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082P04AtanDown ^ 2)) * q11EdgeS001G027082P04AtanH5)) = N3.frac (3310545133460985976491383) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3310545133460985976491383 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3310545133460985976491383 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082P04AtanDown ^ 2)) * q11EdgeS001G027082P04AtanH5)) = q11EdgeS001G027082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P04AtanDown ^ 2) 4 1 q11EdgeS001G027082P04AtanH5 q11EdgeS001G027082P04AtanH4 q11EdgeS001G027082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e95d3cab1ec58ecd : q11EdgeS001G027082P04AtanH3 = N3.frac (9006990981495522080642202827982654966446183809855) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G027082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P04AtanH3_exact : hsum (-q11EdgeS001G027082P04AtanDown ^ 2) 3 3 = q11EdgeS001G027082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G027082P04AtanDown = N3.frac (39441758017) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39441758017 : Int) * (39441758017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1555652275471583772289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanDown) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P04AtanDown ^ 2) = (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanDown) := pow_two q11EdgeS001G027082P04AtanDown
  have hBridge8 : (q11EdgeS001G027082P04AtanDown ^ 2) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P04AtanDown ^ 2)) = N3.frac (-1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P04AtanH3 = N3.frac (9006990981495522080642202827982654966446183809855) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e95d3cab1ec58ecd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P04AtanH4 = N3.frac (3310545133460985976491383) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e8b7a1c1501f2ed8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1555652275471583772289 : Int) * (3310545133460985976491383 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5150057069919960820442439207049459667842685687 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P04AtanDown ^ 2)) * q11EdgeS001G027082P04AtanH4) = N3.frac (-5150057069919960820442439207049459667842685687) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5150057069919960820442439207049459667842685687 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9006990981495522080642202827982654966446183809855 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082P04AtanDown ^ 2)) * q11EdgeS001G027082P04AtanH4)) = N3.frac (9006990981495522080642202827982654966446183809855) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9006990981495522080642202827982654966446183809855 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9006990981495522080642202827982654966446183809855 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082P04AtanDown ^ 2)) * q11EdgeS001G027082P04AtanH4)) = q11EdgeS001G027082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P04AtanDown ^ 2) 3 2 q11EdgeS001G027082P04AtanH4 q11EdgeS001G027082P04AtanH3 q11EdgeS001G027082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_720a289a92624388 : q11EdgeS001G027082P04AtanH2 = N3.frac (19061582143225865105713691064292347579532440177327274979653093654401108037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G027082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P04AtanH2_exact : hsum (-q11EdgeS001G027082P04AtanDown ^ 2) 2 4 = q11EdgeS001G027082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G027082P04AtanDown = N3.frac (39441758017) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39441758017 : Int) * (39441758017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1555652275471583772289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanDown) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P04AtanDown ^ 2) = (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanDown) := pow_two q11EdgeS001G027082P04AtanDown
  have hBridge8 : (q11EdgeS001G027082P04AtanDown ^ 2) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P04AtanDown ^ 2)) = N3.frac (-1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P04AtanH2 = N3.frac (19061582143225865105713691064292347579532440177327274979653093654401108037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_720a289a92624388
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P04AtanH3 = N3.frac (9006990981495522080642202827982654966446183809855) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e95d3cab1ec58ecd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1555652275471583772289 : Int) * (9006990981495522080642202827982654966446183809855 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-14011746015515542611090437187913394932406778705807310251484698794108095 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P04AtanDown ^ 2)) * q11EdgeS001G027082P04AtanH3) = N3.frac (-14011746015515542611090437187913394932406778705807310251484698794108095) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-14011746015515542611090437187913394932406778705807310251484698794108095 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19061582143225865105713691064292347579532440177327274979653093654401108037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082P04AtanDown ^ 2)) * q11EdgeS001G027082P04AtanH3)) = N3.frac (19061582143225865105713691064292347579532440177327274979653093654401108037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19061582143225865105713691064292347579532440177327274979653093654401108037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19061582143225865105713691064292347579532440177327274979653093654401108037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082P04AtanDown ^ 2)) * q11EdgeS001G027082P04AtanH3)) = q11EdgeS001G027082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P04AtanDown ^ 2) 2 3 q11EdgeS001G027082P04AtanH3 q11EdgeS001G027082P04AtanH2 q11EdgeS001G027082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_80cb799fb757085c : q11EdgeS001G027082P04AtanH1 = N3.frac (9607319566086095710102218624425437476578287473728272444082182994762764644317963039378721082384187) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G027082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P04AtanH1_exact : hsum (-q11EdgeS001G027082P04AtanDown ^ 2) 1 5 = q11EdgeS001G027082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G027082P04AtanDown = N3.frac (39441758017) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39441758017 : Int) * (39441758017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1555652275471583772289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanDown) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P04AtanDown ^ 2) = (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanDown) := pow_two q11EdgeS001G027082P04AtanDown
  have hBridge8 : (q11EdgeS001G027082P04AtanDown ^ 2) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P04AtanDown ^ 2)) = N3.frac (-1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P04AtanH1 = N3.frac (9607319566086095710102218624425437476578287473728272444082182994762764644317963039378721082384187) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_80cb799fb757085c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P04AtanH2 = N3.frac (19061582143225865105713691064292347579532440177327274979653093654401108037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_720a289a92624388
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1555652275471583772289 : Int) * (19061582143225865105713691064292347579532440177327274979653093654401108037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-29653193635197825703445713956721477976883320498032045327321134278890759106411317170189895786693 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P04AtanDown ^ 2)) * q11EdgeS001G027082P04AtanH2) = N3.frac (-29653193635197825703445713956721477976883320498032045327321134278890759106411317170189895786693) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-29653193635197825703445713956721477976883320498032045327321134278890759106411317170189895786693 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9607319566086095710102218624425437476578287473728272444082182994762764644317963039378721082384187 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082P04AtanDown ^ 2)) * q11EdgeS001G027082P04AtanH2)) = N3.frac (9607319566086095710102218624425437476578287473728272444082182994762764644317963039378721082384187) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9607319566086095710102218624425437476578287473728272444082182994762764644317963039378721082384187 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9607319566086095710102218624425437476578287473728272444082182994762764644317963039378721082384187 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082P04AtanDown ^ 2)) * q11EdgeS001G027082P04AtanH2)) = q11EdgeS001G027082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P04AtanDown ^ 2) 1 4 q11EdgeS001G027082P04AtanH2 q11EdgeS001G027082P04AtanH1 q11EdgeS001G027082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b93e3aca7d0c69eb : q11EdgeS001G027082P04AtanH0 = N3.frac (8722843245568275206475150876075891090611478968173894161433865032360630846471994388480050120285202776431755290079017122117) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G027082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P04AtanH0_exact : hsum (-q11EdgeS001G027082P04AtanDown ^ 2) 0 6 = q11EdgeS001G027082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G027082P04AtanDown = N3.frac (39441758017) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39441758017 : Int) * (39441758017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1555652275471583772289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanDown) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P04AtanDown ^ 2) = (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanDown) := pow_two q11EdgeS001G027082P04AtanDown
  have hBridge8 : (q11EdgeS001G027082P04AtanDown ^ 2) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P04AtanDown ^ 2)) = N3.frac (-1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P04AtanH0 = N3.frac (8722843245568275206475150876075891090611478968173894161433865032360630846471994388480050120285202776431755290079017122117) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b93e3aca7d0c69eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P04AtanH1 = N3.frac (9607319566086095710102218624425437476578287473728272444082182994762764644317963039378721082384187) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_80cb799fb757085c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1555652275471583772289 : Int) * (9607319566086095710102218624425437476578287473728272444082182994762764644317963039378721082384187 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-14945648544164503639849056531956706803004012444523291650348512964900413575227036707177564398076116073522533051422394043 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P04AtanDown ^ 2)) * q11EdgeS001G027082P04AtanH1) = N3.frac (-14945648544164503639849056531956706803004012444523291650348512964900413575227036707177564398076116073522533051422394043) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-14945648544164503639849056531956706803004012444523291650348512964900413575227036707177564398076116073522533051422394043 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8722843245568275206475150876075891090611478968173894161433865032360630846471994388480050120285202776431755290079017122117 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082P04AtanDown ^ 2)) * q11EdgeS001G027082P04AtanH1)) = N3.frac (8722843245568275206475150876075891090611478968173894161433865032360630846471994388480050120285202776431755290079017122117) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8722843245568275206475150876075891090611478968173894161433865032360630846471994388480050120285202776431755290079017122117 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8722843245568275206475150876075891090611478968173894161433865032360630846471994388480050120285202776431755290079017122117 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082P04AtanDown ^ 2)) * q11EdgeS001G027082P04AtanH1)) = q11EdgeS001G027082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P04AtanDown ^ 2) 0 5 q11EdgeS001G027082P04AtanH1 q11EdgeS001G027082P04AtanH0 q11EdgeS001G027082P04AtanH1_exact hBridge33
theorem q11EdgeS001G027082P04AtanP0_exact : (q11EdgeS001G027082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G027082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G027082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6fe316b76bedc04e : q11EdgeS001G027082P04AtanP1 = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G027082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P04AtanP1_exact : (q11EdgeS001G027082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G027082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G027082P04AtanP1 = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6fe316b76bedc04e
  have hBridge2 : q11EdgeS001G027082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082P04AtanDown = N3.frac (39441758017) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39441758017 : Int) * (39441758017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1555652275471583772289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanDown) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P04AtanDown ^ 2) = (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanDown) := pow_two q11EdgeS001G027082P04AtanDown
  have hBridge10 : (q11EdgeS001G027082P04AtanDown ^ 2) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1555652275471583772289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1555652275471583772289 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P04AtanP0 * (q11EdgeS001G027082P04AtanDown ^ 2)) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1555652275471583772289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1555652275471583772289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P04AtanP0 * (q11EdgeS001G027082P04AtanDown ^ 2)) = q11EdgeS001G027082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P04AtanDown ^ 2) 0 q11EdgeS001G027082P04AtanP0 q11EdgeS001G027082P04AtanP1 q11EdgeS001G027082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_011ea56a76c6ca11 : q11EdgeS001G027082P04AtanP2 = N3.frac (2420054002179916361651320869236323404299521) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G027082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P04AtanP2_exact : (q11EdgeS001G027082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G027082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G027082P04AtanP2 = N3.frac (2420054002179916361651320869236323404299521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_011ea56a76c6ca11
  have hBridge2 : q11EdgeS001G027082P04AtanP1 = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6fe316b76bedc04e
  have hBridge3 : q11EdgeS001G027082P04AtanDown = N3.frac (39441758017) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39441758017 : Int) * (39441758017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1555652275471583772289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanDown) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P04AtanDown ^ 2) = (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanDown) := pow_two q11EdgeS001G027082P04AtanDown
  have hBridge10 : (q11EdgeS001G027082P04AtanDown ^ 2) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1555652275471583772289 : Int) * (1555652275471583772289 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2420054002179916361651320869236323404299521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P04AtanP1 * (q11EdgeS001G027082P04AtanDown ^ 2)) = N3.frac (2420054002179916361651320869236323404299521) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2420054002179916361651320869236323404299521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2420054002179916361651320869236323404299521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P04AtanP1 * (q11EdgeS001G027082P04AtanDown ^ 2)) = q11EdgeS001G027082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P04AtanDown ^ 2) 1 q11EdgeS001G027082P04AtanP1 q11EdgeS001G027082P04AtanP2 q11EdgeS001G027082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_807c9ba2edd76de7 : q11EdgeS001G027082P04AtanP3 = N3.frac (3764762515255300042803696854084505889348310506681021594815773569) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G027082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P04AtanP3_exact : (q11EdgeS001G027082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G027082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G027082P04AtanP3 = N3.frac (3764762515255300042803696854084505889348310506681021594815773569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_807c9ba2edd76de7
  have hBridge2 : q11EdgeS001G027082P04AtanP2 = N3.frac (2420054002179916361651320869236323404299521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_011ea56a76c6ca11
  have hBridge3 : q11EdgeS001G027082P04AtanDown = N3.frac (39441758017) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39441758017 : Int) * (39441758017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1555652275471583772289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanDown) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P04AtanDown ^ 2) = (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanDown) := pow_two q11EdgeS001G027082P04AtanDown
  have hBridge10 : (q11EdgeS001G027082P04AtanDown ^ 2) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2420054002179916361651320869236323404299521 : Int) * (1555652275471583772289 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3764762515255300042803696854084505889348310506681021594815773569 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P04AtanP2 * (q11EdgeS001G027082P04AtanDown ^ 2)) = N3.frac (3764762515255300042803696854084505889348310506681021594815773569) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3764762515255300042803696854084505889348310506681021594815773569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3764762515255300042803696854084505889348310506681021594815773569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P04AtanP2 * (q11EdgeS001G027082P04AtanDown ^ 2)) = q11EdgeS001G027082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P04AtanDown ^ 2) 2 q11EdgeS001G027082P04AtanP2 q11EdgeS001G027082P04AtanP3 q11EdgeS001G027082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b2a7c880afa0e331 : q11EdgeS001G027082P04AtanP4 = N3.frac (5856661373467030626111486693552815159379570792010247035888815459427212860668680829441) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G027082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P04AtanP4_exact : (q11EdgeS001G027082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G027082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G027082P04AtanP4 = N3.frac (5856661373467030626111486693552815159379570792010247035888815459427212860668680829441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b2a7c880afa0e331
  have hBridge2 : q11EdgeS001G027082P04AtanP3 = N3.frac (3764762515255300042803696854084505889348310506681021594815773569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_807c9ba2edd76de7
  have hBridge3 : q11EdgeS001G027082P04AtanDown = N3.frac (39441758017) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39441758017 : Int) * (39441758017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1555652275471583772289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanDown) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P04AtanDown ^ 2) = (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanDown) := pow_two q11EdgeS001G027082P04AtanDown
  have hBridge10 : (q11EdgeS001G027082P04AtanDown ^ 2) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3764762515255300042803696854084505889348310506681021594815773569 : Int) * (1555652275471583772289 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (5856661373467030626111486693552815159379570792010247035888815459427212860668680829441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P04AtanP3 * (q11EdgeS001G027082P04AtanDown ^ 2)) = N3.frac (5856661373467030626111486693552815159379570792010247035888815459427212860668680829441) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5856661373467030626111486693552815159379570792010247035888815459427212860668680829441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (5856661373467030626111486693552815159379570792010247035888815459427212860668680829441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P04AtanP3 * (q11EdgeS001G027082P04AtanDown ^ 2)) = q11EdgeS001G027082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P04AtanDown ^ 2) 3 q11EdgeS001G027082P04AtanP3 q11EdgeS001G027082P04AtanP4 q11EdgeS001G027082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ed8708934529ff4c : q11EdgeS001G027082P04AtanP5 = N3.frac (9110928592300517294523866835690813173762981199630055379590358135240342243948957021624290092820124191160449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G027082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P04AtanP5_exact : (q11EdgeS001G027082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G027082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G027082P04AtanP5 = N3.frac (9110928592300517294523866835690813173762981199630055379590358135240342243948957021624290092820124191160449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ed8708934529ff4c
  have hBridge2 : q11EdgeS001G027082P04AtanP4 = N3.frac (5856661373467030626111486693552815159379570792010247035888815459427212860668680829441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b2a7c880afa0e331
  have hBridge3 : q11EdgeS001G027082P04AtanDown = N3.frac (39441758017) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39441758017 : Int) * (39441758017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1555652275471583772289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanDown) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P04AtanDown ^ 2) = (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanDown) := pow_two q11EdgeS001G027082P04AtanDown
  have hBridge10 : (q11EdgeS001G027082P04AtanDown ^ 2) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5856661373467030626111486693552815159379570792010247035888815459427212860668680829441 : Int) * (1555652275471583772289 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (9110928592300517294523866835690813173762981199630055379590358135240342243948957021624290092820124191160449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P04AtanP4 * (q11EdgeS001G027082P04AtanDown ^ 2)) = N3.frac (9110928592300517294523866835690813173762981199630055379590358135240342243948957021624290092820124191160449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9110928592300517294523866835690813173762981199630055379590358135240342243948957021624290092820124191160449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (9110928592300517294523866835690813173762981199630055379590358135240342243948957021624290092820124191160449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P04AtanP4 * (q11EdgeS001G027082P04AtanDown ^ 2)) = q11EdgeS001G027082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P04AtanDown ^ 2) 4 q11EdgeS001G027082P04AtanP4 q11EdgeS001G027082P04AtanP5 q11EdgeS001G027082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_821a5f6657667ff7 : q11EdgeS001G027082P04AtanP6 = N3.frac (14173436796271413287515684951217114274882527431731807924939857288320594992526940197623903314380304231805051497272384487878997761) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G027082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P04AtanP6_exact : (q11EdgeS001G027082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G027082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G027082P04AtanP6 = N3.frac (14173436796271413287515684951217114274882527431731807924939857288320594992526940197623903314380304231805051497272384487878997761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_821a5f6657667ff7
  have hBridge2 : q11EdgeS001G027082P04AtanP5 = N3.frac (9110928592300517294523866835690813173762981199630055379590358135240342243948957021624290092820124191160449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ed8708934529ff4c
  have hBridge3 : q11EdgeS001G027082P04AtanDown = N3.frac (39441758017) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39441758017 : Int) * (39441758017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1555652275471583772289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanDown) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P04AtanDown ^ 2) = (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanDown) := pow_two q11EdgeS001G027082P04AtanDown
  have hBridge10 : (q11EdgeS001G027082P04AtanDown ^ 2) = N3.frac (1555652275471583772289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9110928592300517294523866835690813173762981199630055379590358135240342243948957021624290092820124191160449 : Int) * (1555652275471583772289 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (14173436796271413287515684951217114274882527431731807924939857288320594992526940197623903314380304231805051497272384487878997761 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P04AtanP5 * (q11EdgeS001G027082P04AtanDown ^ 2)) = N3.frac (14173436796271413287515684951217114274882527431731807924939857288320594992526940197623903314380304231805051497272384487878997761) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14173436796271413287515684951217114274882527431731807924939857288320594992526940197623903314380304231805051497272384487878997761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (14173436796271413287515684951217114274882527431731807924939857288320594992526940197623903314380304231805051497272384487878997761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P04AtanP5 * (q11EdgeS001G027082P04AtanDown ^ 2)) = q11EdgeS001G027082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P04AtanDown ^ 2) 5 q11EdgeS001G027082P04AtanP5 q11EdgeS001G027082P04AtanP6 q11EdgeS001G027082P04AtanP5_exact hBridge19
def q11EdgeS001G027082P04AtanSeries : QI := ⟨((1351753013423147944070416087537267060016926529448307936977078649648909304950855684577845492022829349096825170344124152979005152846222811980860386516231336503 : Rat) / (45045 * 2 ^ 507)), ((1351753013440317243341204333684284522907306514025715900085358840271967633334726781003358780641441852218304415881302577521202458636853752289956979109411081673 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G027082P04AtanShifted : QI := ⟨((1351753013423147944070416087537267060016926529448307936977078649648909304950855684577845492022829349096825170344124152979005152846222811980860386516231336503 : Rat) / (45045 * 2 ^ 507)), ((1351753013440317243341204333684284522907306514025715900085358840271967633334726781003358780641441852218304415881302577521202458636853752289956979109411081673 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G027082P04AtanPositive : QI := ⟨((539680564861090065517887029838245878257033681636946679954738665349368711929735018431389938972748068956082189968031871477582758658439699741957394581283875404942716546194971 : Rat) / (859165191650390625 * 2 ^ 507)), ((539680564861417543914591821275469956581020044622735243750738255666904582187816969698977278576332426883963393855491120026240534305221765020663127213705173736952142614618597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G027082P04AtanValue : QI := ⟨((824180118667 : Rat) / 549755813888), ((206045029667 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_6ffb38086e993f61 : q11EdgeS001G027082P04AtanSeries.lo = N3.frac (1351753013423147944070416087537267060016926529448307936977078649648909304950855684577845492022829349096825170344124152979005152846222811980860386516231336503) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G027082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f19a3c1da8b5449 : q11EdgeS001G027082P04AtanSeries.hi = N3.frac (1351753013440317243341204333684284522907306514025715900085358840271967633334726781003358780641441852218304415881302577521202458636853752289956979109411081673) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G027082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P04AtanSeries_exact : atser q11EdgeS001G027082P04AtanRatio = q11EdgeS001G027082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G027082P04AtanRatio q11EdgeS001G027082P04AtanDown q11EdgeS001G027082P04AtanUp q11EdgeS001G027082P04AtanH0 q11EdgeS001G027082P04AtanP6 q11EdgeS001G027082P04AtanSeries
    q11EdgeS001G027082P04AtanDown_exact q11EdgeS001G027082P04AtanUp_exact q11EdgeS001G027082P04AtanH0_exact q11EdgeS001G027082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P04AtanDown = N3.frac (39441758017) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G027082P04AtanUp = N3.frac (78883516035) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G027082P04AtanH0 = N3.frac (8722843245568275206475150876075891090611478968173894161433865032360630846471994388480050120285202776431755290079017122117) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b93e3aca7d0c69eb
  have hBridge7 : q11EdgeS001G027082P04AtanP6 = N3.frac (14173436796271413287515684951217114274882527431731807924939857288320594992526940197623903314380304231805051497272384487878997761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_821a5f6657667ff7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (39441758017 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39441758017 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G027082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (39441758017 : Int) * (8722843245568275206475150876075891090611478968173894161433865032360630846471994388480050120285202776431755290079017122117 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (344044272511926818345853612377750850923544174025199577891843638355405876124014280837812029276320710933797842865856234139738452761989 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanH0) = N3.frac (344044272511926818345853612377750850923544174025199577891843638355405876124014280837812029276320710933797842865856234139738452761989) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (39441758017 : Int) * (14173436796271413287515684951217114274882527431731807924939857288320594992526940197623903314380304231805051497272384487878997761 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (559025264387780810740792092937913870858953068063730455417400750444454708012709498628112152900792235821695916273640924507507899265846799937 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanP6) = N3.frac (559025264387780810740792092937913870858953068063730455417400750444454708012709498628112152900792235821695916273640924507507899265846799937) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (559025264387780810740792092937913870858953068063730455417400750444454708012709498628112152900792235821695916273640924507507899265846799937 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (559025264387780810740792092937913870858953068063730455417400750444454708012709498628112152900792235821695916273640924507507899265846799937 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanP6) / (13 : Rat)) = N3.frac (559025264387780810740792092937913870858953068063730455417400750444454708012709498628112152900792235821695916273640924507507899265846799937) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((344044272511926818345853612377750850923544174025199577891843638355405876124014280837812029276320710933797842865856234139738452761989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (559025264387780810740792092937913870858953068063730455417400750444454708012709498628112152900792235821695916273640924507507899265846799937 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1351753013423147944070416087537267060016926529448307936977078649648909304950855684577845492022829349096825170344124152979005152846222811980860386516231336503 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanH0) - ((q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanP6) / (13 : Rat))) = N3.frac (1351753013423147944070416087537267060016926529448307936977078649648909304950855684577845492022829349096825170344124152979005152846222811980860386516231336503) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((344044272511926818345853612377750850923544174025199577891843638355405876124014280837812029276320710933797842865856234139738452761989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (559025264387780810740792092937913870858953068063730455417400750444454708012709498628112152900792235821695916273640924507507899265846799937 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1351753013423151818115498294858285493706130589191432989521840331300965347538056264648972020099654841914044772834318397331704929177829649010602298834554899913 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanH0) + ((q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanP6) / (13 : Rat))) = N3.frac (1351753013423151818115498294858285493706130589191432989521840331300965347538056264648972020099654841914044772834318397331704929177829649010602298834554899913) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((78883516035 : Int) * 549755813888 - (39441758017 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G027082P04AtanUp - q11EdgeS001G027082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1351753013423151818115498294858285493706130589191432989521840331300965347538056264648972020099654841914044772834318397331704929177829649010602298834554899913 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1351753013440317243341204333684284522907306514025715900085358840271967633334726781003358780641441852218304415881302577521202458636853752289956979109411081673 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanH0) + ((q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G027082P04AtanUp - q11EdgeS001G027082P04AtanDown)) = N3.frac (1351753013440317243341204333684284522907306514025715900085358840271967633334726781003358780641441852218304415881302577521202458636853752289956979109411081673) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G027082P04AtanSeries.lo = N3.frac (1351753013423147944070416087537267060016926529448307936977078649648909304950855684577845492022829349096825170344124152979005152846222811980860386516231336503) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ffb38086e993f61
  have hBridge52 : q11EdgeS001G027082P04AtanSeries.hi = N3.frac (1351753013440317243341204333684284522907306514025715900085358840271967633334726781003358780641441852218304415881302577521202458636853752289956979109411081673) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f19a3c1da8b5449
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1351753013423147944070416087537267060016926529448307936977078649648909304950855684577845492022829349096825170344124152979005152846222811980860386516231336503 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1351753013423147944070416087537267060016926529448307936977078649648909304950855684577845492022829349096825170344124152979005152846222811980860386516231336503 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanH0) - ((q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanP6) / (13 : Rat))) = q11EdgeS001G027082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1351753013440317243341204333684284522907306514025715900085358840271967633334726781003358780641441852218304415881302577521202458636853752289956979109411081673 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1351753013440317243341204333684284522907306514025715900085358840271967633334726781003358780641441852218304415881302577521202458636853752289956979109411081673 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanH0) + ((q11EdgeS001G027082P04AtanDown * q11EdgeS001G027082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G027082P04AtanUp - q11EdgeS001G027082P04AtanDown)) = q11EdgeS001G027082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dbbd4ff55bbb5832 : q11EdgeS001G027082P04AtanShifted.lo = N3.frac (1351753013423147944070416087537267060016926529448307936977078649648909304950855684577845492022829349096825170344124152979005152846222811980860386516231336503) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G027082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86910f84ff90797c : q11EdgeS001G027082P04AtanShifted.hi = N3.frac (1351753013440317243341204333684284522907306514025715900085358840271967633334726781003358780641441852218304415881302577521202458636853752289956979109411081673) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G027082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P04AtanShifted_exact : atanS q11EdgeS001G027082P04AtanReduced = q11EdgeS001G027082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G027082P04AtanReduced q11EdgeS001G027082P04AtanRatio q11EdgeS001G027082P04AtanIndex q11EdgeS001G027082P04AtanSeries q11EdgeS001G027082P04AtanShifted
    q11EdgeS001G027082P04AtanIndex_exact q11EdgeS001G027082P04AtanRatio_exact q11EdgeS001G027082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P04AtanSeries.lo = N3.frac (1351753013423147944070416087537267060016926529448307936977078649648909304950855684577845492022829349096825170344124152979005152846222811980860386516231336503) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ffb38086e993f61
  have hBridge5 : q11EdgeS001G027082P04AtanSeries.hi = N3.frac (1351753013440317243341204333684284522907306514025715900085358840271967633334726781003358780641441852218304415881302577521202458636853752289956979109411081673) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f19a3c1da8b5449
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1351753013423147944070416087537267060016926529448307936977078649648909304950855684577845492022829349096825170344124152979005152846222811980860386516231336503 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1351753013423147944070416087537267060016926529448307936977078649648909304950855684577845492022829349096825170344124152979005152846222811980860386516231336503 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G027082P04AtanSeries.lo) = N3.frac (1351753013423147944070416087537267060016926529448307936977078649648909304950855684577845492022829349096825170344124152979005152846222811980860386516231336503) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1351753013440317243341204333684284522907306514025715900085358840271967633334726781003358780641441852218304415881302577521202458636853752289956979109411081673 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1351753013440317243341204333684284522907306514025715900085358840271967633334726781003358780641441852218304415881302577521202458636853752289956979109411081673 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G027082P04AtanSeries.hi) = N3.frac (1351753013440317243341204333684284522907306514025715900085358840271967633334726781003358780641441852218304415881302577521202458636853752289956979109411081673) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G027082P04AtanShifted.lo = N3.frac (1351753013423147944070416087537267060016926529448307936977078649648909304950855684577845492022829349096825170344124152979005152846222811980860386516231336503) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dbbd4ff55bbb5832
  have hBridge17 : q11EdgeS001G027082P04AtanShifted.hi = N3.frac (1351753013440317243341204333684284522907306514025715900085358840271967633334726781003358780641441852218304415881302577521202458636853752289956979109411081673) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_86910f84ff90797c
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1351753013423147944070416087537267060016926529448307936977078649648909304950855684577845492022829349096825170344124152979005152846222811980860386516231336503 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1351753013423147944070416087537267060016926529448307936977078649648909304950855684577845492022829349096825170344124152979005152846222811980860386516231336503 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G027082P04AtanSeries.lo) = q11EdgeS001G027082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1351753013440317243341204333684284522907306514025715900085358840271967633334726781003358780641441852218304415881302577521202458636853752289956979109411081673 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1351753013440317243341204333684284522907306514025715900085358840271967633334726781003358780641441852218304415881302577521202458636853752289956979109411081673 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G027082P04AtanSeries.hi) = q11EdgeS001G027082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G027082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c3a0b7bbfbf27e92 : q11EdgeS001G027082P04AtanPositive.lo = N3.frac (539680564861090065517887029838245878257033681636946679954738665349368711929735018431389938972748068956082189968031871477582758658439699741957394581283875404942716546194971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G027082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_88870b3aef84bf84 : q11EdgeS001G027082P04AtanPositive.hi = N3.frac (539680564861417543914591821275469956581020044622735243750738255666904582187816969698977278576332426883963393855491120026240534305221765020663127213705173736952142614618597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G027082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P04AtanPositive_exact : atanP q11EdgeS001G027082P04AtanMagnitude = q11EdgeS001G027082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G027082P04AtanMagnitude q11EdgeS001G027082P04AtanReduced q11EdgeS001G027082P04AtanShifted q11EdgeS001G027082P04AtanPositive
    q11EdgeS001G027082P04AtanReduced_exact q11EdgeS001G027082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P04AtanMagnitude = N3.frac (516869641816757952979) (37082367887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt7 : (1 : Int) * 37082367887500000000 < (516869641816757952979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479787273929257952978 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G027082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G027082P04AtanShifted.lo = N3.frac (1351753013423147944070416087537267060016926529448307936977078649648909304950855684577845492022829349096825170344124152979005152846222811980860386516231336503) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dbbd4ff55bbb5832
  have hBridge24 : q11EdgeS001G027082P04AtanShifted.hi = N3.frac (1351753013440317243341204333684284522907306514025715900085358840271967633334726781003358780641441852218304415881302577521202458636853752289956979109411081673) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_86910f84ff90797c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1351753013440317243341204333684284522907306514025715900085358840271967633334726781003358780641441852218304415881302577521202458636853752289956979109411081673 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (539680564861090065517887029838245878257033681636946679954738665349368711929735018431389938972748068956082189968031871477582758658439699741957394581283875404942716546194971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082P04AtanShifted.hi) = N3.frac (539680564861090065517887029838245878257033681636946679954738665349368711929735018431389938972748068956082189968031871477582758658439699741957394581283875404942716546194971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1351753013423147944070416087537267060016926529448307936977078649648909304950855684577845492022829349096825170344124152979005152846222811980860386516231336503 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (539680564861417543914591821275469956581020044622735243750738255666904582187816969698977278576332426883963393855491120026240534305221765020663127213705173736952142614618597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082P04AtanShifted.lo) = N3.frac (539680564861417543914591821275469956581020044622735243750738255666904582187816969698977278576332426883963393855491120026240534305221765020663127213705173736952142614618597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G027082P04AtanPositive.lo = N3.frac (539680564861090065517887029838245878257033681636946679954738665349368711929735018431389938972748068956082189968031871477582758658439699741957394581283875404942716546194971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c3a0b7bbfbf27e92
  have hBridge46 : q11EdgeS001G027082P04AtanPositive.hi = N3.frac (539680564861417543914591821275469956581020044622735243750738255666904582187816969698977278576332426883963393855491120026240534305221765020663127213705173736952142614618597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_88870b3aef84bf84
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (539680564861090065517887029838245878257033681636946679954738665349368711929735018431389938972748068956082189968031871477582758658439699741957394581283875404942716546194971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (539680564861090065517887029838245878257033681636946679954738665349368711929735018431389938972748068956082189968031871477582758658439699741957394581283875404942716546194971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082P04AtanShifted.hi) = q11EdgeS001G027082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (539680564861417543914591821275469956581020044622735243750738255666904582187816969698977278576332426883963393855491120026240534305221765020663127213705173736952142614618597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (539680564861417543914591821275469956581020044622735243750738255666904582187816969698977278576332426883963393855491120026240534305221765020663127213705173736952142614618597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082P04AtanShifted.lo) = q11EdgeS001G027082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G027082P04AtanValue_exact : atanI q11EdgeS001G027082P04AtanArgument = q11EdgeS001G027082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G027082P04AtanArgument q11EdgeS001G027082P04AtanMagnitude q11EdgeS001G027082P04AtanPositive q11EdgeS001G027082P04AtanValue
    q11EdgeS001G027082P04AtanMagnitude_exact q11EdgeS001G027082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P04AtanArgument = N3.frac (516869641816757952979) (37082367887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt7 : (0 : Int) * 37082367887500000000 ≤ (516869641816757952979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 516869641816757952979 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G027082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082P04AtanPositive.lo = N3.frac (539680564861090065517887029838245878257033681636946679954738665349368711929735018431389938972748068956082189968031871477582758658439699741957394581283875404942716546194971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c3a0b7bbfbf27e92
  have hBridge10 : q11EdgeS001G027082P04AtanPositive.hi = N3.frac (539680564861417543914591821275469956581020044622735243750738255666904582187816969698977278576332426883963393855491120026240534305221765020663127213705173736952142614618597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_88870b3aef84bf84
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1648360237334 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (539680564861090065517887029838245878257033681636946679954738665349368711929735018431389938972748068956082189968031871477582758658439699741957394581283875404942716546194971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 110774716117381415530274178714187315292090442037153721749030182152354411801615590892454671279472011743186230501985276510755348398981364162478085047020625742201263275114496 rfl
  have hInt13 : (539680564861090065517887029838245878257033681636946679954738665349368711929735018431389938972748068956082189968031871477582758658439699741957394581283875404942716546194971 : Int) * 1099511627776 < ((1648360237334 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 249210342312017291829940982158857615888570302503885959506523674478237255334733445544842451056515177609503444025665952489757814006070900315273827856454574257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G027082P04AtanPositive.lo) = N3.frac (1648360237334) 1099511627776 := root129_rdn_cert (1648360237334 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1648360237336 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (539680564861417543914591821275469956581020044622735243750738255666904582187816969698977278576332426883963393855491120026240534305221765020663127213705173736952142614618597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 110855962710342615850891894708706255841809031800845187556469750254194202496528870241505498359957723445354040574810488863001996906760296860909373382543167210190240871350271 rfl
  have hInt17 : (539680564861417543914591821275469956581020044622735243750738255666904582187816969698977278576332426883963393855491120026240534305221765020663127213705173736952142614618597 : Int) * 1099511627776 ≤ (1648360237336 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 249129095719056091509323266164338675338851712740194493699084106376397464639820166195791623976029465907335633952840740137511165498291967616842539520932032789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G027082P04AtanPositive.hi) = N3.frac (1648360237336) 1099511627776 := root129_rup_cert (1648360237336 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G027082P04AtanValue.lo = N3.frac (824180118667) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G027082P04AtanValue.hi = N3.frac (206045029667) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1648360237334 : Int) * 549755813888 = (824180118667 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G027082P04AtanPositive.lo) = q11EdgeS001G027082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1648360237336 : Int) * 137438953472 = (206045029667 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G027082P04AtanPositive.hi) = q11EdgeS001G027082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G027082P04 : EV := ⟨⟨((-44137748857 : Rat) / 68719476736), ((-176550995087 : Rat) / 274877906944)⟩, ⟨((276566601159 : Rat) / 549755813888), ((69141650393 : Rat) / 137438953472)⟩, ⟨((824180118667 : Rat) / 549755813888), ((206045029667 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G027082P04AtU_exact : edge q11EdgeS001G027082P04U q11EdgeS001G027082Y = q11EdgeS001G027082P04 := by
  refine q11Edge082_exact q11EdgeS001G027082P04U q11EdgeS001G027082Y q11EdgeS001G027082P04LogArgument q11EdgeS001G027082P04AtanArgument q11EdgeS001G027082P04LogValue q11EdgeS001G027082P04AtanValue q11EdgeS001G027082P04
    q11EdgeS001G027082P04LogArgument_exact q11EdgeS001G027082P04AtanArgument_exact q11EdgeS001G027082P04LogValue_exact q11EdgeS001G027082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P04U = N3.frac (516869641816757952979) (313339100403512605000) := rfl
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
  have hInt18 : (0 : Int) * 313339100403512605000 ≤ (516869641816757952979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 516869641816757952979 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G027082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62667820080702521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62667820080702520 rfl
  have hInt22 : (0 : Int) * 62667820080702521 ≤ (7416473577500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7416473577500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G027082P04LogValue.lo = N3.frac (276566601159) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G027082P04LogValue.hi = N3.frac (69141650393) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (276566601159 : Int) * (549755813888 : Int) = (276566601159 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P04LogValue.lo) = N3.frac (276566601159) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (69141650393 : Int) * (137438953472 : Int) = (69141650393 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P04LogValue.hi) = N3.frac (69141650393) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G027082P04AtanValue.lo = N3.frac (824180118667) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G027082P04AtanValue.hi = N3.frac (206045029667) (137438953472) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((276566601159 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-273189212729 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P04LogValue.lo) - (1 : Rat)) = N3.frac (-273189212729) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172259992165266821375842058240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (516869641816757952979 : Int) * (-273189212729 : Int) * (172259992165266821375842058240000 : Int) = (-141203210531440322453482610269691 : Int) * 313339100403512605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P04LogValue.lo) - (1 : Rat))) = N3.frac (-141203210531440322453482610269691) (172259992165266821375842058240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1076624951032917633599012864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7416473577500000 : Int) * (824180118667 : Int) * (1076624951032917633599012864 : Int) = (191015939787331875662265625 : Int) * 62667820080702521 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G027082Y * q11EdgeS001G027082P04AtanValue.lo) = N3.frac (191015939787331875662265625) (1076624951032917633599012864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172259992165266821375842058240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1076624951032917633599012864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172259992165266821375842058240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-141203210531440322453482610269691 : Int) * 1076624951032917633599012864 + (191015939787331875662265625 : Int) * 172259992165266821375842058240000) * (172259992165266821375842058240000 : Int) = (-110640660165467222347520110269691 : Int) * 172259992165266821375842058240000 * 1076624951032917633599012864 := rfl
  have hBridge57 : ((q11EdgeS001G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P04AtanValue.lo)) = N3.frac (-110640660165467222347520110269691) (172259992165266821375842058240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((69141650393 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-68297303079 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P04LogValue.hi) - (1 : Rat)) = N3.frac (-68297303079) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43064998041316705343960514560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (516869641816757952979 : Int) * (-68297303079 : Int) * (43064998041316705343960514560000 : Int) = (-35300802579493290095790393922341 : Int) * 313339100403512605000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS001G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P04LogValue.hi) - (1 : Rat))) = N3.frac (-35300802579493290095790393922341) (43064998041316705343960514560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269156237758229408399753216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7416473577500000 : Int) * (206045029667 : Int) * (269156237758229408399753216 : Int) = (47753984946890910115390625 : Int) * 62667820080702521 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G027082Y * q11EdgeS001G027082P04AtanValue.hi) = N3.frac (47753984946890910115390625) (269156237758229408399753216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43064998041316705343960514560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269156237758229408399753216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43064998041316705343960514560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-35300802579493290095790393922341 : Int) * 269156237758229408399753216 + (47753984946890910115390625 : Int) * 43064998041316705343960514560000) * (43064998041316705343960514560000 : Int) = (-27660164987990744477327893922341 : Int) * 43064998041316705343960514560000 * 269156237758229408399753216 := rfl
  have hBridge77 : ((q11EdgeS001G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P04AtanValue.hi)) = N3.frac (-27660164987990744477327893922341) (43064998041316705343960514560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172259992165266821375842058240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-706203981712 : Int) * 172259992165266821375842058240000 ≤ (-110640660165467222347520110269691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45246457610375176398433140342784 rfl
  have hInt80 : (-110640660165467222347520110269691 : Int) * 1099511627776 < ((-706203981712 : Int)+1) * 172259992165266821375842058240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127013534554891644977408917897215 rfl
  have hBridge81 : (rdn ((q11EdgeS001G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P04AtanValue.lo))) = N3.frac (-706203981712) 1099511627776 := root129_rdn_cert (-706203981712 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43064998041316705343960514560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-706203980348 : Int)-1) * 43064998041316705343960514560000 < (-27660164987990744477327893922341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1319118922839536719158138896383 rfl
  have hInt84 : (-27660164987990744477327893922341 : Int) * 1099511627776 ≤ (-706203980348 : Int) * 43064998041316705343960514560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41745879118477168624802375663616 rfl
  have hBridge85 : (rup ((q11EdgeS001G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P04AtanValue.hi))) = N3.frac (-706203980348) 1099511627776 := root129_rup_cert (-706203980348 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G027082P04.g.lo = N3.frac (-44137748857) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-706203981712 : Int) * 68719476736 = (-44137748857 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P04AtanValue.lo))) = q11EdgeS001G027082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G027082P04.g.hi = N3.frac (-176550995087) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-706203980348 : Int) * 274877906944 = (-176550995087 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G027082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P04AtanValue.hi))) = q11EdgeS001G027082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G027082P04.l.lo = N3.frac (276566601159) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (276566601159 : Int) * 549755813888 = (276566601159 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P04LogValue.lo) = q11EdgeS001G027082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G027082P04.l.hi = N3.frac (69141650393) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (69141650393 : Int) * 137438953472 = (69141650393 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P04LogValue.hi) = q11EdgeS001G027082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G027082P04.a.lo = N3.frac (824180118667) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (824180118667 : Int) * 549755813888 = (824180118667 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G027082P04AtanValue.lo = q11EdgeS001G027082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G027082P04.a.hi = N3.frac (206045029667) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (206045029667 : Int) * 137438953472 = (206045029667 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G027082P04AtanValue.hi = q11EdgeS001G027082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G027082P04_exact : edge (q11EdgeS001G027082X - pinnedEdge 4) q11EdgeS001G027082Y = q11EdgeS001G027082P04 := by
  rw [q11EdgeS001G027082P04U_exact]
  exact q11EdgeS001G027082P04AtU_exact

end Li2Lean.P0.Q11Data
end
