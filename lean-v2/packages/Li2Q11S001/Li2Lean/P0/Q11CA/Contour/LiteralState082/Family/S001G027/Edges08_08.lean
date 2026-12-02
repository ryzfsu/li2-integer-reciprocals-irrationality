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
def q11EdgeS001G027082P08U : Rat := ((360200091615001650479 : Rat) / 313339100403512605000)
def q11EdgeS001G027082P08LogArgument : Rat := ((131119208007599473526255267269894080929441 : Rat) / 98181391841682553141533422393886025000000)
def q11EdgeS001G027082P08AtanArgument : Rat := ((360200091615001650479 : Rat) / 37082367887500000000)
theorem q11EdgeS001G027082P08U_exact : q11EdgeS001G027082X - pinnedEdge 8 = q11EdgeS001G027082P08U := by
  have hBridge1 : q11EdgeS001G027082X = N3.frac (751873967119392406729) (313339100403512605000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751873967119392406729 : Int) * 32 - (40 : Int) * 313339100403512605000) * (313339100403512605000 : Int) = (360200091615001650479 : Int) * 313339100403512605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G027082X - pinnedEdge 8) = N3.frac (360200091615001650479) (313339100403512605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G027082P08U = N3.frac (360200091615001650479) (313339100403512605000) := rfl
  have hInt9 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (360200091615001650479 : Int) * 313339100403512605000 = (360200091615001650479 : Int) * 313339100403512605000 := rfl
  have hBridge12 : (q11EdgeS001G027082X - pinnedEdge 8) = q11EdgeS001G027082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G027082P08LogArgument_exact : q11EdgeS001G027082P08U ^ 2 + q11EdgeS001G027082Y ^ 2 = q11EdgeS001G027082P08LogArgument := by
  have hBridge1 : q11EdgeS001G027082P08U = N3.frac (360200091615001650479) (313339100403512605000) := rfl
  have hInt2 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (360200091615001650479 : Int) * (360200091615001650479 : Int) * (98181391841682553141533422393886025000000 : Int) = (129744105999455582313599017269894080929441 : Int) * 313339100403512605000 * 313339100403512605000 := rfl
  have hBridge6 : (q11EdgeS001G027082P08U * q11EdgeS001G027082P08U) = N3.frac (129744105999455582313599017269894080929441) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P08U ^ 2) = (q11EdgeS001G027082P08U * q11EdgeS001G027082P08U) := pow_two q11EdgeS001G027082P08U
  have hBridge8 : (q11EdgeS001G027082P08U ^ 2) = N3.frac (129744105999455582313599017269894080929441) (98181391841682553141533422393886025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((129744105999455582313599017269894080929441 : Int) * 3927255673667302125661336895755441 + (55004080325755648506250000000000 : Int) * 98181391841682553141533422393886025000000) * (98181391841682553141533422393886025000000 : Int) = (131119208007599473526255267269894080929441 : Int) * 98181391841682553141533422393886025000000 * 3927255673667302125661336895755441 := rfl
  have hBridge21 : ((q11EdgeS001G027082P08U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = N3.frac (131119208007599473526255267269894080929441) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G027082P08LogArgument = N3.frac (131119208007599473526255267269894080929441) (98181391841682553141533422393886025000000) := rfl
  have hInt23 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131119208007599473526255267269894080929441 : Int) * 98181391841682553141533422393886025000000 = (131119208007599473526255267269894080929441 : Int) * 98181391841682553141533422393886025000000 := rfl
  have hBridge26 : ((q11EdgeS001G027082P08U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = q11EdgeS001G027082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G027082P08AtanArgument_exact : q11EdgeS001G027082P08U / q11EdgeS001G027082Y = q11EdgeS001G027082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G027082P08U = N3.frac (360200091615001650479) (313339100403512605000) := rfl
  have hBridge2 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7416473577500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (360200091615001650479 : Int) * 62667820080702521 * (37082367887500000000 : Int) = (360200091615001650479 : Int) * 313339100403512605000 * (7416473577500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G027082P08U / q11EdgeS001G027082Y) = N3.frac (360200091615001650479) (37082367887500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G027082P08AtanArgument = N3.frac (360200091615001650479) (37082367887500000000) := rfl
  have hInt10 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (360200091615001650479 : Int) * 37082367887500000000 = (360200091615001650479 : Int) * 37082367887500000000 := rfl
  have hBridge13 : (q11EdgeS001G027082P08U / q11EdgeS001G027082Y) = q11EdgeS001G027082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G027082P08LogK : Int := 1
def q11EdgeS001G027082P08LogDown : Rat := ((734187462231 : Rat) / 1099511627776)
def q11EdgeS001G027082P08LogUp : Rat := ((91773432779 : Rat) / 137438953472)
def q11EdgeS001G027082P08LogY : Rat := ((-365324165545 : Rat) / 1833699090007)
theorem q11EdgeS001G027082P08LogK_exact : logRed q11EdgeS001G027082P08LogArgument = q11EdgeS001G027082P08LogK := by
  have hBridge1 : q11EdgeS001G027082P08LogArgument = N3.frac (131119208007599473526255267269894080929441) (98181391841682553141533422393886025000000) := rfl
  have hInt2 : (98181391841682553141533422393886025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-33082932870281156506336491122591922039839 : Int) * 131119208007599473526255267269894080929441 + (44181569186904154738657936797801846715430 : Int) * 98181391841682553141533422393886025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G027082P08LogArgument.num = (131119208007599473526255267269894080929441 : Int) ∧ q11EdgeS001G027082P08LogArgument.den = (98181391841682553141533422393886025000000 : Nat) := N3.canonical hInt2 (-33082932870281156506336491122591922039839) (44181569186904154738657936797801846715430) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 131119208007599473526255267269894080929441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (131119208007599473526255267269894080929441 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 131119208007599473526255267269894080929441 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98181391841682553141533422393886025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98181391841682553141533422393886025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98181391841682553141533422393886025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131119208007599473526255267269894080929441 : Int) * 1 * (98181391841682553141533422393886025000000 : Int) = (131119208007599473526255267269894080929441 : Int) * 98181391841682553141533422393886025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G027082P08LogArgument / pow2z (0 : Int)) = N3.frac (131119208007599473526255267269894080929441) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (98181391841682553141533422393886025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98181391841682553141533422393886024999999 rfl
  have hInt41 : (4 : Int) * 98181391841682553141533422393886025000000 < (131119208007599473526255267269894080929441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 632056656068208012632112234138142788322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G027082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 136 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G027082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G027082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 131119208007599473526255267269894080929441 : Int) - (Nat.log2 98181391841682553141533422393886025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G027082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G027082P08LogDown_exact : rdn (q11EdgeS001G027082P08LogArgument / pow2z q11EdgeS001G027082P08LogK) = q11EdgeS001G027082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G027082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G027082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P08LogArgument = N3.frac (131119208007599473526255267269894080929441) (98181391841682553141533422393886025000000) := rfl
  have hInt10 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196362783683365106283066844787772050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131119208007599473526255267269894080929441 : Int) * 1 * (196362783683365106283066844787772050000000 : Int) = (131119208007599473526255267269894080929441 : Int) * 98181391841682553141533422393886025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P08LogArgument / pow2z q11EdgeS001G027082P08LogK) = N3.frac (131119208007599473526255267269894080929441) (196362783683365106283066844787772050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196362783683365106283066844787772050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734187462231 : Int) * 196362783683365106283066844787772050000000 ≤ (131119208007599473526255267269894080929441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30988882911107687144445271824709361753216 rfl
  have hInt18 : (131119208007599473526255267269894080929441 : Int) * 1099511627776 < ((734187462231 : Int)+1) * 196362783683365106283066844787772050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165373900772257419138621572963062688246783 rfl
  have hBridge19 : (rdn (q11EdgeS001G027082P08LogArgument / pow2z q11EdgeS001G027082P08LogK)) = N3.frac (734187462231) 1099511627776 := root129_rdn_cert (734187462231 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082P08LogDown = N3.frac (734187462231) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734187462231 : Int) * 1099511627776 = (734187462231 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G027082P08LogArgument / pow2z q11EdgeS001G027082P08LogK)) = q11EdgeS001G027082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082P08LogUp_exact : rup (q11EdgeS001G027082P08LogArgument / pow2z q11EdgeS001G027082P08LogK) = q11EdgeS001G027082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G027082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G027082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P08LogArgument = N3.frac (131119208007599473526255267269894080929441) (98181391841682553141533422393886025000000) := rfl
  have hInt10 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196362783683365106283066844787772050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131119208007599473526255267269894080929441 : Int) * 1 * (196362783683365106283066844787772050000000 : Int) = (131119208007599473526255267269894080929441 : Int) * 98181391841682553141533422393886025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P08LogArgument / pow2z q11EdgeS001G027082P08LogK) = N3.frac (131119208007599473526255267269894080929441) (196362783683365106283066844787772050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196362783683365106283066844787772050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734187462232 : Int)-1) * 196362783683365106283066844787772050000000 < (131119208007599473526255267269894080929441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30988882911107687144445271824709361753215 rfl
  have hInt18 : (131119208007599473526255267269894080929441 : Int) * 1099511627776 ≤ (734187462232 : Int) * 196362783683365106283066844787772050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165373900772257419138621572963062688246784 rfl
  have hBridge19 : (rup (q11EdgeS001G027082P08LogArgument / pow2z q11EdgeS001G027082P08LogK)) = N3.frac (734187462232) 1099511627776 := root129_rup_cert (734187462232 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082P08LogUp = N3.frac (91773432779) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734187462232 : Int) * 137438953472 = (91773432779 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G027082P08LogArgument / pow2z q11EdgeS001G027082P08LogK)) = q11EdgeS001G027082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082P08LogY_exact : logCoordinate q11EdgeS001G027082P08LogDown = q11EdgeS001G027082P08LogY := by
  have hBridge1 : q11EdgeS001G027082P08LogDown = N3.frac (734187462231) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((734187462231 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-365324165545 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G027082P08LogDown - (1 : Rat)) = N3.frac (-365324165545) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((734187462231 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1833699090007 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G027082P08LogDown + (1 : Rat)) = N3.frac (1833699090007) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-365324165545 : Int) * 1099511627776 * (1833699090007 : Int) = (-365324165545 : Int) * 1099511627776 * (1833699090007 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G027082P08LogDown - (1 : Rat)) / (q11EdgeS001G027082P08LogDown + (1 : Rat))) = N3.frac (-365324165545) (1833699090007) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G027082P08LogDown = ((q11EdgeS001G027082P08LogDown - (1 : Rat)) / (q11EdgeS001G027082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G027082P08LogDown = N3.frac (-365324165545) (1833699090007) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G027082P08LogY = N3.frac (-365324165545) (1833699090007) := rfl
  have hInt23 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-365324165545 : Int) * 1833699090007 = (-365324165545 : Int) * 1833699090007 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G027082P08LogDown = q11EdgeS001G027082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G027082P08LogH0 : Rat := ((301898675337939184461742143251255878158016048877142211156306054589483527483115359173803208514709572336240048240610966104374332 : Rat) / 297861196170324879137551830874153874983625964242792700505804877289295204091641041638709495617818714222432925072515729431247557)
def q11EdgeS001G027082P08LogH1 : Rat := ((30251958262985226896347006419703928838849855773110889263950212170289101968563831376445241707434937991 : Rat) / 88584510627135309221855113651357174925955579090391061885408594114395539980682124960540911814618287093)
def q11EdgeS001G027082P08LogH2 : Rat := ((27115936813591034820578713279396441225496709104836458199680900216632188385632 : Rat) / 131726045956013081411695934683046891120787077971571296065640159291288955353785)
def q11EdgeS001G027082P08LogH3 : Rat := ((1154979079602355603421647708276952851783491392072399 : Rat) / 7835117476120238064107051594661393866680510177303893)
def q11EdgeS001G027082P08LogH4 : Rat := ((38188131592997853846183764 : Rat) / 332882782916557488838744851)
def q11EdgeS001G027082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082P08LogP1 : Rat := ((133461745931150565147025 : Rat) / 3362452352692499887260049)
def q11EdgeS001G027082P08LogP2 : Rat := ((17812037626990984431557651090874048659866350625 : Rat) / 11306085824127327653834129285225676575296551482401)
def q11EdgeS001G027082P08LogP3 : Rat := ((2377225640289564784296246418148664238750675026302142838173703325640625 : Rat) / 38016174879080254375669822419349752127211277913873389917933667905133897649)
def q11EdgeS001G027082P08LogP4 : Rat := ((317268684425342619840352256181246640772272298474498184996863219170521025985760687155437890625 : Rat) / 127827576662532913740050669049577452995606896234330536631181232488305252497376803694864230612724801)
def q11EdgeS001G027082P08LogP5 : Rat := ((42343232552685463072875942635196424777075950994068540186935142491331994094763265949730426767062340331905208994140625 : Rat) / 429814135887914688510175802127206168807541073943423810253686691615144594648832671917329719506231910854881565761205958775249)
def q11EdgeS001G027082P08LogP6 : Rat := ((5651201744850131259424060446266863636470117700296897191839814857409605976360234064253670098046166122580285952650866056526113010566650390625 : Rat) / 1445229552436812593401544304478564253651432858109974261166222414624142514806606481493673831591722958910687821765885306314170331165870439270407727201)
theorem q11EdgeS001G027082P08LogH6_exact : hsum (q11EdgeS001G027082P08LogY ^ 2) 6 0 = q11EdgeS001G027082P08LogH6 := by
  have hBridge1 : q11EdgeS001G027082P08LogY = N3.frac (-365324165545) (1833699090007) := rfl
  have hInt2 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365324165545 : Int) * (-365324165545 : Int) * (3362452352692499887260049 : Int) = (133461745931150565147025 : Int) * 1833699090007 * 1833699090007 := rfl
  have hBridge6 : (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) = N3.frac (133461745931150565147025) (3362452352692499887260049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P08LogY ^ 2) = (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) := pow_two q11EdgeS001G027082P08LogY
  have hBridge8 : (q11EdgeS001G027082P08LogY ^ 2) = N3.frac (133461745931150565147025) (3362452352692499887260049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G027082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G027082P08LogH5_exact : hsum (q11EdgeS001G027082P08LogY ^ 2) 5 1 = q11EdgeS001G027082P08LogH5 := by
  have hBridge1 : q11EdgeS001G027082P08LogY = N3.frac (-365324165545) (1833699090007) := rfl
  have hInt2 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365324165545 : Int) * (-365324165545 : Int) * (3362452352692499887260049 : Int) = (133461745931150565147025 : Int) * 1833699090007 * 1833699090007 := rfl
  have hBridge6 : (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) = N3.frac (133461745931150565147025) (3362452352692499887260049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P08LogY ^ 2) = (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) := pow_two q11EdgeS001G027082P08LogY
  have hBridge8 : (q11EdgeS001G027082P08LogY ^ 2) = N3.frac (133461745931150565147025) (3362452352692499887260049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133461745931150565147025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3362452352692499887260049 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G027082P08LogY ^ 2) * q11EdgeS001G027082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082P08LogY ^ 2) * q11EdgeS001G027082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082P08LogY ^ 2) * q11EdgeS001G027082P08LogH6)) = q11EdgeS001G027082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P08LogY ^ 2) 5 0 q11EdgeS001G027082P08LogH6 q11EdgeS001G027082P08LogH5 q11EdgeS001G027082P08LogH6_exact hBridge32
theorem q11EdgeS001G027082P08LogH4_exact : hsum (q11EdgeS001G027082P08LogY ^ 2) 4 2 = q11EdgeS001G027082P08LogH4 := by
  have hBridge1 : q11EdgeS001G027082P08LogY = N3.frac (-365324165545) (1833699090007) := rfl
  have hInt2 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365324165545 : Int) * (-365324165545 : Int) * (3362452352692499887260049 : Int) = (133461745931150565147025 : Int) * 1833699090007 * 1833699090007 := rfl
  have hBridge6 : (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) = N3.frac (133461745931150565147025) (3362452352692499887260049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P08LogY ^ 2) = (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) := pow_two q11EdgeS001G027082P08LogY
  have hBridge8 : (q11EdgeS001G027082P08LogY ^ 2) = N3.frac (133461745931150565147025) (3362452352692499887260049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P08LogH4 = N3.frac (38188131592997853846183764) (332882782916557488838744851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36986975879617498759860539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133461745931150565147025 : Int) * (1 : Int) * (36986975879617498759860539 : Int) = (133461745931150565147025 : Int) * 3362452352692499887260049 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G027082P08LogY ^ 2) * q11EdgeS001G027082P08LogH5) = N3.frac (133461745931150565147025) (36986975879617498759860539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36986975879617498759860539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (332882782916557488838744851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36986975879617498759860539 + (133461745931150565147025 : Int) * 9) * (332882782916557488838744851 : Int) = (38188131592997853846183764 : Int) * 9 * 36986975879617498759860539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082P08LogY ^ 2) * q11EdgeS001G027082P08LogH5)) = N3.frac (38188131592997853846183764) (332882782916557488838744851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332882782916557488838744851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (332882782916557488838744851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38188131592997853846183764 : Int) * 332882782916557488838744851 = (38188131592997853846183764 : Int) * 332882782916557488838744851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082P08LogY ^ 2) * q11EdgeS001G027082P08LogH5)) = q11EdgeS001G027082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P08LogY ^ 2) 4 1 q11EdgeS001G027082P08LogH5 q11EdgeS001G027082P08LogH4 q11EdgeS001G027082P08LogH5_exact hBridge32
theorem q11EdgeS001G027082P08LogH3_exact : hsum (q11EdgeS001G027082P08LogY ^ 2) 3 3 = q11EdgeS001G027082P08LogH3 := by
  have hBridge1 : q11EdgeS001G027082P08LogY = N3.frac (-365324165545) (1833699090007) := rfl
  have hInt2 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365324165545 : Int) * (-365324165545 : Int) * (3362452352692499887260049 : Int) = (133461745931150565147025 : Int) * 1833699090007 * 1833699090007 := rfl
  have hBridge6 : (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) = N3.frac (133461745931150565147025) (3362452352692499887260049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P08LogY ^ 2) = (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) := pow_two q11EdgeS001G027082P08LogY
  have hBridge8 : (q11EdgeS001G027082P08LogY ^ 2) = N3.frac (133461745931150565147025) (3362452352692499887260049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P08LogH3 = N3.frac (1154979079602355603421647708276952851783491392072399) (7835117476120238064107051594661393866680510177303893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P08LogH4 = N3.frac (38188131592997853846183764) (332882782916557488838744851) := rfl
  have hInt19 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (332882782916557488838744851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1119302496588605437729578799237341980954358596757699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133461745931150565147025 : Int) * (38188131592997853846183764 : Int) * (1119302496588605437729578799237341980954358596757699 : Int) = (5096654716250023670295558434230124404161827902100 : Int) * 3362452352692499887260049 * 332882782916557488838744851 := rfl
  have hBridge23 : ((q11EdgeS001G027082P08LogY ^ 2) * q11EdgeS001G027082P08LogH4) = N3.frac (5096654716250023670295558434230124404161827902100) (1119302496588605437729578799237341980954358596757699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1119302496588605437729578799237341980954358596757699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7835117476120238064107051594661393866680510177303893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1119302496588605437729578799237341980954358596757699 + (5096654716250023670295558434230124404161827902100 : Int) * 7) * (7835117476120238064107051594661393866680510177303893 : Int) = (1154979079602355603421647708276952851783491392072399 : Int) * 7 * 1119302496588605437729578799237341980954358596757699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082P08LogY ^ 2) * q11EdgeS001G027082P08LogH4)) = N3.frac (1154979079602355603421647708276952851783491392072399) (7835117476120238064107051594661393866680510177303893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7835117476120238064107051594661393866680510177303893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7835117476120238064107051594661393866680510177303893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1154979079602355603421647708276952851783491392072399 : Int) * 7835117476120238064107051594661393866680510177303893 = (1154979079602355603421647708276952851783491392072399 : Int) * 7835117476120238064107051594661393866680510177303893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082P08LogY ^ 2) * q11EdgeS001G027082P08LogH4)) = q11EdgeS001G027082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P08LogY ^ 2) 3 2 q11EdgeS001G027082P08LogH4 q11EdgeS001G027082P08LogH3 q11EdgeS001G027082P08LogH4_exact hBridge32
theorem q11EdgeS001G027082P08LogH2_exact : hsum (q11EdgeS001G027082P08LogY ^ 2) 2 4 = q11EdgeS001G027082P08LogH2 := by
  have hBridge1 : q11EdgeS001G027082P08LogY = N3.frac (-365324165545) (1833699090007) := rfl
  have hInt2 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365324165545 : Int) * (-365324165545 : Int) * (3362452352692499887260049 : Int) = (133461745931150565147025 : Int) * 1833699090007 * 1833699090007 := rfl
  have hBridge6 : (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) = N3.frac (133461745931150565147025) (3362452352692499887260049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P08LogY ^ 2) = (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) := pow_two q11EdgeS001G027082P08LogY
  have hBridge8 : (q11EdgeS001G027082P08LogY ^ 2) = N3.frac (133461745931150565147025) (3362452352692499887260049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P08LogH2 = N3.frac (27115936813591034820578713279396441225496709104836458199680900216632188385632) (131726045956013081411695934683046891120787077971571296065640159291288955353785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P08LogH3 = N3.frac (1154979079602355603421647708276952851783491392072399) (7835117476120238064107051594661393866680510177303893) := rfl
  have hInt19 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7835117476120238064107051594661393866680510177303893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26345209191202616282339186936609378224157415594314259213128031858257791070757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133461745931150565147025 : Int) * (1154979079602355603421647708276952851783491392072399 : Int) * (26345209191202616282339186936609378224157415594314259213128031858257791070757 : Int) = (154145524477683707647905268557412600267858702104439797310573671674879462975 : Int) * 3362452352692499887260049 * 7835117476120238064107051594661393866680510177303893 := rfl
  have hBridge23 : ((q11EdgeS001G027082P08LogY ^ 2) * q11EdgeS001G027082P08LogH3) = N3.frac (154145524477683707647905268557412600267858702104439797310573671674879462975) (26345209191202616282339186936609378224157415594314259213128031858257791070757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26345209191202616282339186936609378224157415594314259213128031858257791070757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (131726045956013081411695934683046891120787077971571296065640159291288955353785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26345209191202616282339186936609378224157415594314259213128031858257791070757 + (154145524477683707647905268557412600267858702104439797310573671674879462975 : Int) * 5) * (131726045956013081411695934683046891120787077971571296065640159291288955353785 : Int) = (27115936813591034820578713279396441225496709104836458199680900216632188385632 : Int) * 5 * 26345209191202616282339186936609378224157415594314259213128031858257791070757 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082P08LogY ^ 2) * q11EdgeS001G027082P08LogH3)) = N3.frac (27115936813591034820578713279396441225496709104836458199680900216632188385632) (131726045956013081411695934683046891120787077971571296065640159291288955353785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (131726045956013081411695934683046891120787077971571296065640159291288955353785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (131726045956013081411695934683046891120787077971571296065640159291288955353785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27115936813591034820578713279396441225496709104836458199680900216632188385632 : Int) * 131726045956013081411695934683046891120787077971571296065640159291288955353785 = (27115936813591034820578713279396441225496709104836458199680900216632188385632 : Int) * 131726045956013081411695934683046891120787077971571296065640159291288955353785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082P08LogY ^ 2) * q11EdgeS001G027082P08LogH3)) = q11EdgeS001G027082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P08LogY ^ 2) 2 3 q11EdgeS001G027082P08LogH3 q11EdgeS001G027082P08LogH2 q11EdgeS001G027082P08LogH3_exact hBridge32
theorem q11EdgeS001G027082P08LogH1_exact : hsum (q11EdgeS001G027082P08LogY ^ 2) 1 5 = q11EdgeS001G027082P08LogH1 := by
  have hBridge1 : q11EdgeS001G027082P08LogY = N3.frac (-365324165545) (1833699090007) := rfl
  have hInt2 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365324165545 : Int) * (-365324165545 : Int) * (3362452352692499887260049 : Int) = (133461745931150565147025 : Int) * 1833699090007 * 1833699090007 := rfl
  have hBridge6 : (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) = N3.frac (133461745931150565147025) (3362452352692499887260049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P08LogY ^ 2) = (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) := pow_two q11EdgeS001G027082P08LogY
  have hBridge8 : (q11EdgeS001G027082P08LogY ^ 2) = N3.frac (133461745931150565147025) (3362452352692499887260049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P08LogH1 = N3.frac (30251958262985226896347006419703928838849855773110889263950212170289101968563831376445241707434937991) (88584510627135309221855113651357174925955579090391061885408594114395539980682124960540911814618287093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P08LogH2 = N3.frac (27115936813591034820578713279396441225496709104836458199680900216632188385632) (131726045956013081411695934683046891120787077971571296065640159291288955353785) := rfl
  have hInt19 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (131726045956013081411695934683046891120787077971571296065640159291288955353785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88584510627135309221855113651357174925955579090391061885408594114395539980682124960540911814618287093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133461745931150565147025 : Int) * (27115936813591034820578713279396441225496709104836458199680900216632188385632 : Int) * (88584510627135309221855113651357174925955579090391061885408594114395539980682124960540911814618287093 : Int) = (723788053940123822395301869251537196864662742980535302147347465490588641669789722931604435895508960 : Int) * 3362452352692499887260049 * 131726045956013081411695934683046891120787077971571296065640159291288955353785 := rfl
  have hBridge23 : ((q11EdgeS001G027082P08LogY ^ 2) * q11EdgeS001G027082P08LogH2) = N3.frac (723788053940123822395301869251537196864662742980535302147347465490588641669789722931604435895508960) (88584510627135309221855113651357174925955579090391061885408594114395539980682124960540911814618287093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88584510627135309221855113651357174925955579090391061885408594114395539980682124960540911814618287093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88584510627135309221855113651357174925955579090391061885408594114395539980682124960540911814618287093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 88584510627135309221855113651357174925955579090391061885408594114395539980682124960540911814618287093 + (723788053940123822395301869251537196864662742980535302147347465490588641669789722931604435895508960 : Int) * 3) * (88584510627135309221855113651357174925955579090391061885408594114395539980682124960540911814618287093 : Int) = (30251958262985226896347006419703928838849855773110889263950212170289101968563831376445241707434937991 : Int) * 3 * 88584510627135309221855113651357174925955579090391061885408594114395539980682124960540911814618287093 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082P08LogY ^ 2) * q11EdgeS001G027082P08LogH2)) = N3.frac (30251958262985226896347006419703928838849855773110889263950212170289101968563831376445241707434937991) (88584510627135309221855113651357174925955579090391061885408594114395539980682124960540911814618287093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88584510627135309221855113651357174925955579090391061885408594114395539980682124960540911814618287093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88584510627135309221855113651357174925955579090391061885408594114395539980682124960540911814618287093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30251958262985226896347006419703928838849855773110889263950212170289101968563831376445241707434937991 : Int) * 88584510627135309221855113651357174925955579090391061885408594114395539980682124960540911814618287093 = (30251958262985226896347006419703928838849855773110889263950212170289101968563831376445241707434937991 : Int) * 88584510627135309221855113651357174925955579090391061885408594114395539980682124960540911814618287093 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082P08LogY ^ 2) * q11EdgeS001G027082P08LogH2)) = q11EdgeS001G027082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P08LogY ^ 2) 1 4 q11EdgeS001G027082P08LogH2 q11EdgeS001G027082P08LogH1 q11EdgeS001G027082P08LogH2_exact hBridge32
theorem q11EdgeS001G027082P08LogH0_exact : hsum (q11EdgeS001G027082P08LogY ^ 2) 0 6 = q11EdgeS001G027082P08LogH0 := by
  have hBridge1 : q11EdgeS001G027082P08LogY = N3.frac (-365324165545) (1833699090007) := rfl
  have hInt2 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365324165545 : Int) * (-365324165545 : Int) * (3362452352692499887260049 : Int) = (133461745931150565147025 : Int) * 1833699090007 * 1833699090007 := rfl
  have hBridge6 : (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) = N3.frac (133461745931150565147025) (3362452352692499887260049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P08LogY ^ 2) = (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) := pow_two q11EdgeS001G027082P08LogY
  have hBridge8 : (q11EdgeS001G027082P08LogY ^ 2) = N3.frac (133461745931150565147025) (3362452352692499887260049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P08LogH0 = N3.frac (301898675337939184461742143251255878158016048877142211156306054589483527483115359173803208514709572336240048240610966104374332) (297861196170324879137551830874153874983625964242792700505804877289295204091641041638709495617818714222432925072515729431247557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P08LogH1 = N3.frac (30251958262985226896347006419703928838849855773110889263950212170289101968563831376445241707434937991) (88584510627135309221855113651357174925955579090391061885408594114395539980682124960540911814618287093) := rfl
  have hInt19 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88584510627135309221855113651357174925955579090391061885408594114395539980682124960540911814618287093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (297861196170324879137551830874153874983625964242792700505804877289295204091641041638709495617818714222432925072515729431247557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133461745931150565147025 : Int) * (30251958262985226896347006419703928838849855773110889263950212170289101968563831376445241707434937991 : Int) * (297861196170324879137551830874153874983625964242792700505804877289295204091641041638709495617818714222432925072515729431247557 : Int) = (4037479167614305324190312377102003174390084634349510650501177300188323391474317535093712896890858113807123168095236673126775 : Int) * 3362452352692499887260049 * 88584510627135309221855113651357174925955579090391061885408594114395539980682124960540911814618287093 := rfl
  have hBridge23 : ((q11EdgeS001G027082P08LogY ^ 2) * q11EdgeS001G027082P08LogH1) = N3.frac (4037479167614305324190312377102003174390084634349510650501177300188323391474317535093712896890858113807123168095236673126775) (297861196170324879137551830874153874983625964242792700505804877289295204091641041638709495617818714222432925072515729431247557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (297861196170324879137551830874153874983625964242792700505804877289295204091641041638709495617818714222432925072515729431247557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (297861196170324879137551830874153874983625964242792700505804877289295204091641041638709495617818714222432925072515729431247557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 297861196170324879137551830874153874983625964242792700505804877289295204091641041638709495617818714222432925072515729431247557 + (4037479167614305324190312377102003174390084634349510650501177300188323391474317535093712896890858113807123168095236673126775 : Int) * 1) * (297861196170324879137551830874153874983625964242792700505804877289295204091641041638709495617818714222432925072515729431247557 : Int) = (301898675337939184461742143251255878158016048877142211156306054589483527483115359173803208514709572336240048240610966104374332 : Int) * 1 * 297861196170324879137551830874153874983625964242792700505804877289295204091641041638709495617818714222432925072515729431247557 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082P08LogY ^ 2) * q11EdgeS001G027082P08LogH1)) = N3.frac (301898675337939184461742143251255878158016048877142211156306054589483527483115359173803208514709572336240048240610966104374332) (297861196170324879137551830874153874983625964242792700505804877289295204091641041638709495617818714222432925072515729431247557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (297861196170324879137551830874153874983625964242792700505804877289295204091641041638709495617818714222432925072515729431247557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (297861196170324879137551830874153874983625964242792700505804877289295204091641041638709495617818714222432925072515729431247557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (301898675337939184461742143251255878158016048877142211156306054589483527483115359173803208514709572336240048240610966104374332 : Int) * 297861196170324879137551830874153874983625964242792700505804877289295204091641041638709495617818714222432925072515729431247557 = (301898675337939184461742143251255878158016048877142211156306054589483527483115359173803208514709572336240048240610966104374332 : Int) * 297861196170324879137551830874153874983625964242792700505804877289295204091641041638709495617818714222432925072515729431247557 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082P08LogY ^ 2) * q11EdgeS001G027082P08LogH1)) = q11EdgeS001G027082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P08LogY ^ 2) 0 5 q11EdgeS001G027082P08LogH1 q11EdgeS001G027082P08LogH0 q11EdgeS001G027082P08LogH1_exact hBridge32
theorem q11EdgeS001G027082P08LogP0_exact : (q11EdgeS001G027082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G027082P08LogP0 := by
  have hBridge1 : q11EdgeS001G027082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G027082P08LogP1_exact : (q11EdgeS001G027082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G027082P08LogP1 := by
  have hBridge1 : q11EdgeS001G027082P08LogP1 = N3.frac (133461745931150565147025) (3362452352692499887260049) := rfl
  have hBridge2 : q11EdgeS001G027082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082P08LogY = N3.frac (-365324165545) (1833699090007) := rfl
  have hInt4 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365324165545 : Int) * (-365324165545 : Int) * (3362452352692499887260049 : Int) = (133461745931150565147025 : Int) * 1833699090007 * 1833699090007 := rfl
  have hBridge8 : (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) = N3.frac (133461745931150565147025) (3362452352692499887260049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P08LogY ^ 2) = (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) := pow_two q11EdgeS001G027082P08LogY
  have hBridge10 : (q11EdgeS001G027082P08LogY ^ 2) = N3.frac (133461745931150565147025) (3362452352692499887260049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133461745931150565147025 : Int) * (3362452352692499887260049 : Int) = (133461745931150565147025 : Int) * 1 * 3362452352692499887260049 := rfl
  have hBridge15 : (q11EdgeS001G027082P08LogP0 * (q11EdgeS001G027082P08LogY ^ 2)) = N3.frac (133461745931150565147025) (3362452352692499887260049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133461745931150565147025 : Int) * 3362452352692499887260049 = (133461745931150565147025 : Int) * 3362452352692499887260049 := rfl
  have hBridge19 : (q11EdgeS001G027082P08LogP0 * (q11EdgeS001G027082P08LogY ^ 2)) = q11EdgeS001G027082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P08LogY ^ 2) 0 q11EdgeS001G027082P08LogP0 q11EdgeS001G027082P08LogP1 q11EdgeS001G027082P08LogP0_exact hBridge19
theorem q11EdgeS001G027082P08LogP2_exact : (q11EdgeS001G027082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G027082P08LogP2 := by
  have hBridge1 : q11EdgeS001G027082P08LogP2 = N3.frac (17812037626990984431557651090874048659866350625) (11306085824127327653834129285225676575296551482401) := rfl
  have hBridge2 : q11EdgeS001G027082P08LogP1 = N3.frac (133461745931150565147025) (3362452352692499887260049) := rfl
  have hBridge3 : q11EdgeS001G027082P08LogY = N3.frac (-365324165545) (1833699090007) := rfl
  have hInt4 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365324165545 : Int) * (-365324165545 : Int) * (3362452352692499887260049 : Int) = (133461745931150565147025 : Int) * 1833699090007 * 1833699090007 := rfl
  have hBridge8 : (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) = N3.frac (133461745931150565147025) (3362452352692499887260049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P08LogY ^ 2) = (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) := pow_two q11EdgeS001G027082P08LogY
  have hBridge10 : (q11EdgeS001G027082P08LogY ^ 2) = N3.frac (133461745931150565147025) (3362452352692499887260049) := hBridge9.trans hBridge8
  have hInt11 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11306085824127327653834129285225676575296551482401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133461745931150565147025 : Int) * (133461745931150565147025 : Int) * (11306085824127327653834129285225676575296551482401 : Int) = (17812037626990984431557651090874048659866350625 : Int) * 3362452352692499887260049 * 3362452352692499887260049 := rfl
  have hBridge15 : (q11EdgeS001G027082P08LogP1 * (q11EdgeS001G027082P08LogY ^ 2)) = N3.frac (17812037626990984431557651090874048659866350625) (11306085824127327653834129285225676575296551482401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11306085824127327653834129285225676575296551482401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11306085824127327653834129285225676575296551482401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17812037626990984431557651090874048659866350625 : Int) * 11306085824127327653834129285225676575296551482401 = (17812037626990984431557651090874048659866350625 : Int) * 11306085824127327653834129285225676575296551482401 := rfl
  have hBridge19 : (q11EdgeS001G027082P08LogP1 * (q11EdgeS001G027082P08LogY ^ 2)) = q11EdgeS001G027082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P08LogY ^ 2) 1 q11EdgeS001G027082P08LogP1 q11EdgeS001G027082P08LogP2 q11EdgeS001G027082P08LogP1_exact hBridge19
theorem q11EdgeS001G027082P08LogP3_exact : (q11EdgeS001G027082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G027082P08LogP3 := by
  have hBridge1 : q11EdgeS001G027082P08LogP3 = N3.frac (2377225640289564784296246418148664238750675026302142838173703325640625) (38016174879080254375669822419349752127211277913873389917933667905133897649) := rfl
  have hBridge2 : q11EdgeS001G027082P08LogP2 = N3.frac (17812037626990984431557651090874048659866350625) (11306085824127327653834129285225676575296551482401) := rfl
  have hBridge3 : q11EdgeS001G027082P08LogY = N3.frac (-365324165545) (1833699090007) := rfl
  have hInt4 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365324165545 : Int) * (-365324165545 : Int) * (3362452352692499887260049 : Int) = (133461745931150565147025 : Int) * 1833699090007 * 1833699090007 := rfl
  have hBridge8 : (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) = N3.frac (133461745931150565147025) (3362452352692499887260049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P08LogY ^ 2) = (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) := pow_two q11EdgeS001G027082P08LogY
  have hBridge10 : (q11EdgeS001G027082P08LogY ^ 2) = N3.frac (133461745931150565147025) (3362452352692499887260049) := hBridge9.trans hBridge8
  have hInt11 : (11306085824127327653834129285225676575296551482401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38016174879080254375669822419349752127211277913873389917933667905133897649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17812037626990984431557651090874048659866350625 : Int) * (133461745931150565147025 : Int) * (38016174879080254375669822419349752127211277913873389917933667905133897649 : Int) = (2377225640289564784296246418148664238750675026302142838173703325640625 : Int) * 11306085824127327653834129285225676575296551482401 * 3362452352692499887260049 := rfl
  have hBridge15 : (q11EdgeS001G027082P08LogP2 * (q11EdgeS001G027082P08LogY ^ 2)) = N3.frac (2377225640289564784296246418148664238750675026302142838173703325640625) (38016174879080254375669822419349752127211277913873389917933667905133897649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38016174879080254375669822419349752127211277913873389917933667905133897649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38016174879080254375669822419349752127211277913873389917933667905133897649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2377225640289564784296246418148664238750675026302142838173703325640625 : Int) * 38016174879080254375669822419349752127211277913873389917933667905133897649 = (2377225640289564784296246418148664238750675026302142838173703325640625 : Int) * 38016174879080254375669822419349752127211277913873389917933667905133897649 := rfl
  have hBridge19 : (q11EdgeS001G027082P08LogP2 * (q11EdgeS001G027082P08LogY ^ 2)) = q11EdgeS001G027082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P08LogY ^ 2) 2 q11EdgeS001G027082P08LogP2 q11EdgeS001G027082P08LogP3 q11EdgeS001G027082P08LogP2_exact hBridge19
theorem q11EdgeS001G027082P08LogP4_exact : (q11EdgeS001G027082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G027082P08LogP4 := by
  have hBridge1 : q11EdgeS001G027082P08LogP4 = N3.frac (317268684425342619840352256181246640772272298474498184996863219170521025985760687155437890625) (127827576662532913740050669049577452995606896234330536631181232488305252497376803694864230612724801) := rfl
  have hBridge2 : q11EdgeS001G027082P08LogP3 = N3.frac (2377225640289564784296246418148664238750675026302142838173703325640625) (38016174879080254375669822419349752127211277913873389917933667905133897649) := rfl
  have hBridge3 : q11EdgeS001G027082P08LogY = N3.frac (-365324165545) (1833699090007) := rfl
  have hInt4 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365324165545 : Int) * (-365324165545 : Int) * (3362452352692499887260049 : Int) = (133461745931150565147025 : Int) * 1833699090007 * 1833699090007 := rfl
  have hBridge8 : (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) = N3.frac (133461745931150565147025) (3362452352692499887260049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P08LogY ^ 2) = (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) := pow_two q11EdgeS001G027082P08LogY
  have hBridge10 : (q11EdgeS001G027082P08LogY ^ 2) = N3.frac (133461745931150565147025) (3362452352692499887260049) := hBridge9.trans hBridge8
  have hInt11 : (38016174879080254375669822419349752127211277913873389917933667905133897649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127827576662532913740050669049577452995606896234330536631181232488305252497376803694864230612724801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2377225640289564784296246418148664238750675026302142838173703325640625 : Int) * (133461745931150565147025 : Int) * (127827576662532913740050669049577452995606896234330536631181232488305252497376803694864230612724801 : Int) = (317268684425342619840352256181246640772272298474498184996863219170521025985760687155437890625 : Int) * 38016174879080254375669822419349752127211277913873389917933667905133897649 * 3362452352692499887260049 := rfl
  have hBridge15 : (q11EdgeS001G027082P08LogP3 * (q11EdgeS001G027082P08LogY ^ 2)) = N3.frac (317268684425342619840352256181246640772272298474498184996863219170521025985760687155437890625) (127827576662532913740050669049577452995606896234330536631181232488305252497376803694864230612724801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127827576662532913740050669049577452995606896234330536631181232488305252497376803694864230612724801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127827576662532913740050669049577452995606896234330536631181232488305252497376803694864230612724801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (317268684425342619840352256181246640772272298474498184996863219170521025985760687155437890625 : Int) * 127827576662532913740050669049577452995606896234330536631181232488305252497376803694864230612724801 = (317268684425342619840352256181246640772272298474498184996863219170521025985760687155437890625 : Int) * 127827576662532913740050669049577452995606896234330536631181232488305252497376803694864230612724801 := rfl
  have hBridge19 : (q11EdgeS001G027082P08LogP3 * (q11EdgeS001G027082P08LogY ^ 2)) = q11EdgeS001G027082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P08LogY ^ 2) 3 q11EdgeS001G027082P08LogP3 q11EdgeS001G027082P08LogP4 q11EdgeS001G027082P08LogP3_exact hBridge19
theorem q11EdgeS001G027082P08LogP5_exact : (q11EdgeS001G027082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G027082P08LogP5 := by
  have hBridge1 : q11EdgeS001G027082P08LogP5 = N3.frac (42343232552685463072875942635196424777075950994068540186935142491331994094763265949730426767062340331905208994140625) (429814135887914688510175802127206168807541073943423810253686691615144594648832671917329719506231910854881565761205958775249) := rfl
  have hBridge2 : q11EdgeS001G027082P08LogP4 = N3.frac (317268684425342619840352256181246640772272298474498184996863219170521025985760687155437890625) (127827576662532913740050669049577452995606896234330536631181232488305252497376803694864230612724801) := rfl
  have hBridge3 : q11EdgeS001G027082P08LogY = N3.frac (-365324165545) (1833699090007) := rfl
  have hInt4 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365324165545 : Int) * (-365324165545 : Int) * (3362452352692499887260049 : Int) = (133461745931150565147025 : Int) * 1833699090007 * 1833699090007 := rfl
  have hBridge8 : (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) = N3.frac (133461745931150565147025) (3362452352692499887260049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P08LogY ^ 2) = (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) := pow_two q11EdgeS001G027082P08LogY
  have hBridge10 : (q11EdgeS001G027082P08LogY ^ 2) = N3.frac (133461745931150565147025) (3362452352692499887260049) := hBridge9.trans hBridge8
  have hInt11 : (127827576662532913740050669049577452995606896234330536631181232488305252497376803694864230612724801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (429814135887914688510175802127206168807541073943423810253686691615144594648832671917329719506231910854881565761205958775249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (317268684425342619840352256181246640772272298474498184996863219170521025985760687155437890625 : Int) * (133461745931150565147025 : Int) * (429814135887914688510175802127206168807541073943423810253686691615144594648832671917329719506231910854881565761205958775249 : Int) = (42343232552685463072875942635196424777075950994068540186935142491331994094763265949730426767062340331905208994140625 : Int) * 127827576662532913740050669049577452995606896234330536631181232488305252497376803694864230612724801 * 3362452352692499887260049 := rfl
  have hBridge15 : (q11EdgeS001G027082P08LogP4 * (q11EdgeS001G027082P08LogY ^ 2)) = N3.frac (42343232552685463072875942635196424777075950994068540186935142491331994094763265949730426767062340331905208994140625) (429814135887914688510175802127206168807541073943423810253686691615144594648832671917329719506231910854881565761205958775249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (429814135887914688510175802127206168807541073943423810253686691615144594648832671917329719506231910854881565761205958775249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (429814135887914688510175802127206168807541073943423810253686691615144594648832671917329719506231910854881565761205958775249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42343232552685463072875942635196424777075950994068540186935142491331994094763265949730426767062340331905208994140625 : Int) * 429814135887914688510175802127206168807541073943423810253686691615144594648832671917329719506231910854881565761205958775249 = (42343232552685463072875942635196424777075950994068540186935142491331994094763265949730426767062340331905208994140625 : Int) * 429814135887914688510175802127206168807541073943423810253686691615144594648832671917329719506231910854881565761205958775249 := rfl
  have hBridge19 : (q11EdgeS001G027082P08LogP4 * (q11EdgeS001G027082P08LogY ^ 2)) = q11EdgeS001G027082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P08LogY ^ 2) 4 q11EdgeS001G027082P08LogP4 q11EdgeS001G027082P08LogP5 q11EdgeS001G027082P08LogP4_exact hBridge19
theorem q11EdgeS001G027082P08LogP6_exact : (q11EdgeS001G027082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G027082P08LogP6 := by
  have hBridge1 : q11EdgeS001G027082P08LogP6 = N3.frac (5651201744850131259424060446266863636470117700296897191839814857409605976360234064253670098046166122580285952650866056526113010566650390625) (1445229552436812593401544304478564253651432858109974261166222414624142514806606481493673831591722958910687821765885306314170331165870439270407727201) := rfl
  have hBridge2 : q11EdgeS001G027082P08LogP5 = N3.frac (42343232552685463072875942635196424777075950994068540186935142491331994094763265949730426767062340331905208994140625) (429814135887914688510175802127206168807541073943423810253686691615144594648832671917329719506231910854881565761205958775249) := rfl
  have hBridge3 : q11EdgeS001G027082P08LogY = N3.frac (-365324165545) (1833699090007) := rfl
  have hInt4 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365324165545 : Int) * (-365324165545 : Int) * (3362452352692499887260049 : Int) = (133461745931150565147025 : Int) * 1833699090007 * 1833699090007 := rfl
  have hBridge8 : (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) = N3.frac (133461745931150565147025) (3362452352692499887260049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P08LogY ^ 2) = (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) := pow_two q11EdgeS001G027082P08LogY
  have hBridge10 : (q11EdgeS001G027082P08LogY ^ 2) = N3.frac (133461745931150565147025) (3362452352692499887260049) := hBridge9.trans hBridge8
  have hInt11 : (429814135887914688510175802127206168807541073943423810253686691615144594648832671917329719506231910854881565761205958775249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1445229552436812593401544304478564253651432858109974261166222414624142514806606481493673831591722958910687821765885306314170331165870439270407727201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42343232552685463072875942635196424777075950994068540186935142491331994094763265949730426767062340331905208994140625 : Int) * (133461745931150565147025 : Int) * (1445229552436812593401544304478564253651432858109974261166222414624142514806606481493673831591722958910687821765885306314170331165870439270407727201 : Int) = (5651201744850131259424060446266863636470117700296897191839814857409605976360234064253670098046166122580285952650866056526113010566650390625 : Int) * 429814135887914688510175802127206168807541073943423810253686691615144594648832671917329719506231910854881565761205958775249 * 3362452352692499887260049 := rfl
  have hBridge15 : (q11EdgeS001G027082P08LogP5 * (q11EdgeS001G027082P08LogY ^ 2)) = N3.frac (5651201744850131259424060446266863636470117700296897191839814857409605976360234064253670098046166122580285952650866056526113010566650390625) (1445229552436812593401544304478564253651432858109974261166222414624142514806606481493673831591722958910687821765885306314170331165870439270407727201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1445229552436812593401544304478564253651432858109974261166222414624142514806606481493673831591722958910687821765885306314170331165870439270407727201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1445229552436812593401544304478564253651432858109974261166222414624142514806606481493673831591722958910687821765885306314170331165870439270407727201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5651201744850131259424060446266863636470117700296897191839814857409605976360234064253670098046166122580285952650866056526113010566650390625 : Int) * 1445229552436812593401544304478564253651432858109974261166222414624142514806606481493673831591722958910687821765885306314170331165870439270407727201 = (5651201744850131259424060446266863636470117700296897191839814857409605976360234064253670098046166122580285952650866056526113010566650390625 : Int) * 1445229552436812593401544304478564253651432858109974261166222414624142514806606481493673831591722958910687821765885306314170331165870439270407727201 := rfl
  have hBridge19 : (q11EdgeS001G027082P08LogP5 * (q11EdgeS001G027082P08LogY ^ 2)) = q11EdgeS001G027082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P08LogY ^ 2) 5 q11EdgeS001G027082P08LogP5 q11EdgeS001G027082P08LogP6 q11EdgeS001G027082P08LogP5_exact hBridge19
def q11EdgeS001G027082P08LogPositive : QI := ⟨((318077925233 : Rat) / 1099511627776), ((79519482201 : Rat) / 274877906944)⟩
theorem q11EdgeS001G027082P08LogPositive_exact : logPos q11EdgeS001G027082P08LogArgument q11EdgeS001G027082P08LogK = q11EdgeS001G027082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G027082P08LogArgument q11EdgeS001G027082P08LogK q11EdgeS001G027082P08LogDown q11EdgeS001G027082P08LogUp q11EdgeS001G027082P08LogY q11EdgeS001G027082P08LogH0 q11EdgeS001G027082P08LogP6 q11EdgeS001G027082P08LogPositive
    q11EdgeS001G027082P08LogDown_exact q11EdgeS001G027082P08LogUp_exact q11EdgeS001G027082P08LogY_exact q11EdgeS001G027082P08LogH0_exact q11EdgeS001G027082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P08LogDown = N3.frac (734187462231) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G027082P08LogUp = N3.frac (91773432779) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G027082P08LogY = N3.frac (-365324165545) (1833699090007) := rfl
  have hBridge7 : q11EdgeS001G027082P08LogH0 = N3.frac (301898675337939184461742143251255878158016048877142211156306054589483527483115359173803208514709572336240048240610966104374332) (297861196170324879137551830874153874983625964242792700505804877289295204091641041638709495617818714222432925072515729431247557) := rfl
  have hBridge8 : q11EdgeS001G027082P08LogP6 = N3.frac (5651201744850131259424060446266863636470117700296897191839814857409605976360234064253670098046166122580285952650866056526113010566650390625) (1445229552436812593401544304478564253651432858109974261166222414624142514806606481493673831591722958910687821765885306314170331165870439270407727201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (734187462231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734187462230 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G027082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1833699090007 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1833699090006 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-365324165545 : Int) * 1 < (0 : Int) * 1833699090007 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365324165544 rfl
  have hBridge16 : q11EdgeS001G027082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G027082P08LogY) = N3.frac (365324165545) (1833699090007) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-365324165545) (1833699090007))
  have hInt18 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (297861196170324879137551830874153874983625964242792700505804877289295204091641041638709495617818714222432925072515729431247557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (546187804365921244252081051255732727893567772657266895725836492106482916625231521088195198180224130523970043291067307544272472941641862899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-365324165545 : Int) * (301898675337939184461742143251255878158016048877142211156306054589483527483115359173803208514709572336240048240610966104374332 : Int) * (546187804365921244252081051255732727893567772657266895725836492106482916625231521088195198180224130523970043291067307544272472941641862899 : Int) = (-110290881646973503443443778460224906961353404708759912514973698957534287210292192667142617774679913371760711786311746573056832212216790940 : Int) * 1833699090007 * 297861196170324879137551830874153874983625964242792700505804877289295204091641041638709495617818714222432925072515729431247557 := rfl
  have hBridge22 : (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogH0) = N3.frac (-110290881646973503443443778460224906961353404708759912514973698957534287210292192667142617774679913371760711786311746573056832212216790940) (546187804365921244252081051255732727893567772657266895725836492106482916625231521088195198180224130523970043291067307544272472941641862899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (546187804365921244252081051255732727893567772657266895725836492106482916625231521088195198180224130523970043291067307544272472941641862899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (546187804365921244252081051255732727893567772657266895725836492106482916625231521088195198180224130523970043291067307544272472941641862899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-110290881646973503443443778460224906961353404708759912514973698957534287210292192667142617774679913371760711786311746573056832212216790940 : Int) * (546187804365921244252081051255732727893567772657266895725836492106482916625231521088195198180224130523970043291067307544272472941641862899 : Int) = (-220581763293947006886887556920449813922706809417519825029947397915068574420584385334285235549359826743521423572623493146113664424433581880 : Int) * 1 * 546187804365921244252081051255732727893567772657266895725836492106482916625231521088195198180224130523970043291067307544272472941641862899 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogH0)) = N3.frac (-220581763293947006886887556920449813922706809417519825029947397915068574420584385334285235549359826743521423572623493146113664424433581880) (546187804365921244252081051255732727893567772657266895725836492106482916625231521088195198180224130523970043291067307544272472941641862899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1445229552436812593401544304478564253651432858109974261166222414624142514806606481493673831591722958910687821765885306314170331165870439270407727201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2650116115154607141888009483870837006558511558887918952630694200262056378333554828706697791117011358107777710758560893985026587508054455866208006372334801180407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (365324165545 : Int) * (5651201744850131259424060446266863636470117700296897191839814857409605976360234064253670098046166122580285952650866056526113010566650390625 : Int) * (2650116115154607141888009483870837006558511558887918952630694200262056378333554828706697791117011358107777710758560893985026587508054455866208006372334801180407 : Int) = (2064520561763822203432814799828082268377749978188898365361534146090457463581047505844355941772433973618091147919663022821967037087629321560826416015625 : Int) * 1833699090007 * 1445229552436812593401544304478564253651432858109974261166222414624142514806606481493673831591722958910687821765885306314170331165870439270407727201 := rfl
  have hBridge32 : ((-q11EdgeS001G027082P08LogY) * q11EdgeS001G027082P08LogP6) = N3.frac (2064520561763822203432814799828082268377749978188898365361534146090457463581047505844355941772433973618091147919663022821967037087629321560826416015625) (2650116115154607141888009483870837006558511558887918952630694200262056378333554828706697791117011358107777710758560893985026587508054455866208006372334801180407) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1833699090007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-365324165545 : Int) * (-365324165545 : Int) * (3362452352692499887260049 : Int) = (133461745931150565147025 : Int) * 1833699090007 * 1833699090007 := rfl
  have hBridge37 : (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) = N3.frac (133461745931150565147025) (3362452352692499887260049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G027082P08LogY ^ 2) = (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogY) := pow_two q11EdgeS001G027082P08LogY
  have hBridge39 : (q11EdgeS001G027082P08LogY ^ 2) = N3.frac (133461745931150565147025) (3362452352692499887260049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3362452352692499887260049 - (133461745931150565147025 : Int) * 1) * (3362452352692499887260049 : Int) = (3228990606761349322113024 : Int) * 1 * 3362452352692499887260049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G027082P08LogY ^ 2)) = N3.frac (3228990606761349322113024) (3362452352692499887260049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2650116115154607141888009483870837006558511558887918952630694200262056378333554828706697791117011358107777710758560893985026587508054455866208006372334801180407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3362452352692499887260049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2544928268145981527887729177594138052219381061279602758505931425504403656930735740591513512641310672747559274565447920794335754200689300349894886956315634040832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3228990606761349322113024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2064520561763822203432814799828082268377749978188898365361534146090457463581047505844355941772433973618091147919663022821967037087629321560826416015625 : Int) * 3362452352692499887260049 * (2544928268145981527887729177594138052219381061279602758505931425504403656930735740591513512641310672747559274565447920794335754200689300349894886956315634040832 : Int) = (2064520561763822203432814799828082268377749978188898365361534146090457463581047505844355941772433973618091147919663022821967037087629321560826416015625 : Int) * 2650116115154607141888009483870837006558511558887918952630694200262056378333554828706697791117011358107777710758560893985026587508054455866208006372334801180407 * (3228990606761349322113024 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G027082P08LogY) * q11EdgeS001G027082P08LogP6) / ((1 : Rat) - (q11EdgeS001G027082P08LogY ^ 2))) = N3.frac (2064520561763822203432814799828082268377749978188898365361534146090457463581047505844355941772433973618091147919663022821967037087629321560826416015625) (2544928268145981527887729177594138052219381061279602758505931425504403656930735740591513512641310672747559274565447920794335754200689300349894886956315634040832) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2544928268145981527887729177594138052219381061279602758505931425504403656930735740591513512641310672747559274565447920794335754200689300349894886956315634040832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1272464134072990763943864588797069026109690530639801379252965712752201828465367870295756756320655336373779637282723960397167877100344650174947443478157817020416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2064520561763822203432814799828082268377749978188898365361534146090457463581047505844355941772433973618091147919663022821967037087629321560826416015625 : Int) * (1272464134072990763943864588797069026109690530639801379252965712752201828465367870295756756320655336373779637282723960397167877100344650174947443478157817020416 : Int) = (2064520561763822203432814799828082268377749978188898365361534146090457463581047505844355941772433973618091147919663022821967037087629321560826416015625 : Int) * 1 * 2544928268145981527887729177594138052219381061279602758505931425504403656930735740591513512641310672747559274565447920794335754200689300349894886956315634040832 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G027082P08LogY) * q11EdgeS001G027082P08LogP6) / ((1 : Rat) - (q11EdgeS001G027082P08LogY ^ 2)))) = N3.frac (2064520561763822203432814799828082268377749978188898365361534146090457463581047505844355941772433973618091147919663022821967037087629321560826416015625) (1272464134072990763943864588797069026109690530639801379252965712752201828465367870295756756320655336373779637282723960397167877100344650174947443478157817020416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G027082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G027082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G027082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G027082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((91773432779 : Int) * 1099511627776 - (734187462231 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G027082P08LogUp - q11EdgeS001G027082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734187462231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (734187462231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (734187462231 : Int) = (1 : Int) * 1099511627776 * (734187462231 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G027082P08LogUp - q11EdgeS001G027082P08LogDown) / q11EdgeS001G027082P08LogDown) = N3.frac (1) (734187462231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (546187804365921244252081051255732727893567772657266895725836492106482916625231521088195198180224130523970043291067307544272472941641862899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1272464134072990763943864588797069026109690530639801379252965712752201828465367870295756756320655336373779637282723960397167877100344650174947443478157817020416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (293939214970860866471032720012122945031338512577794118607435079645758622375499978038319810710071382702343096212309234851745779610179614190412859443454455731716096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-220581763293947006886887556920449813922706809417519825029947397915068574420584385334285235549359826743521423572623493146113664424433581880 : Int) * 1272464134072990763943864588797069026109690530639801379252965712752201828465367870295756756320655336373779637282723960397167877100344650174947443478157817020416 - (2064520561763822203432814799828082268377749978188898365361534146090457463581047505844355941772433973618091147919663022821967037087629321560826416015625 : Int) * 546187804365921244252081051255732727893567772657266895725836492106482916625231521088195198180224130523970043291067307544272472941641862899) * (293939214970860866471032720012122945031338512577794118607435079645758622375499978038319810710071382702343096212309234851745779610179614190412859443454455731716096 : Int) = (-118709407426739296076429478907350048278432462445236871022314816511450263488956560869765702264502400362224898599728482991285139518652704866455072928263679852676895 : Int) * 546187804365921244252081051255732727893567772657266895725836492106482916625231521088195198180224130523970043291067307544272472941641862899 * 1272464134072990763943864588797069026109690530639801379252965712752201828465367870295756756320655336373779637282723960397167877100344650174947443478157817020416 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082P08LogY) * q11EdgeS001G027082P08LogP6) / ((1 : Rat) - (q11EdgeS001G027082P08LogY ^ 2))))) = N3.frac (-118709407426739296076429478907350048278432462445236871022314816511450263488956560869765702264502400362224898599728482991285139518652704866455072928263679852676895) (293939214970860866471032720012122945031338512577794118607435079645758622375499978038319810710071382702343096212309234851745779610179614190412859443454455731716096) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G027082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (293939214970860866471032720012122945031338512577794118607435079645758622375499978038319810710071382702343096212309234851745779610179614190412859443454455731716096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (140161139951162751422420845037518951907796150483033236793248691389922438800573338526878266673122111655398891550211541581986322217073256583410672876097896448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-118709407426739296076429478907350048278432462445236871022314816511450263488956560869765702264502400362224898599728482991285139518652704866455072928263679852676895 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 293939214970860866471032720012122945031338512577794118607435079645758622375499978038319810710071382702343096212309234851745779610179614190412859443454455731716096) * (140161139951162751422420845037518951907796150483033236793248691389922438800573338526878266673122111655398891550211541581986322217073256583410672876097896448000000000000000000000 : Int) = (40547242491873064216123661599999272421862673578297509717014222147486571025986910131121922125845464347580332182752070929362993682952930779248951597928790155524153296018780953941 : Int) * 293939214970860866471032720012122945031338512577794118607435079645758622375499978038319810710071382702343096212309234851745779610179614190412859443454455731716096 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082P08LogY) * q11EdgeS001G027082P08LogP6) / ((1 : Rat) - (q11EdgeS001G027082P08LogY ^ 2))))) + ((q11EdgeS001G027082P08LogK : Rat) * L2.lo)) = N3.frac (40547242491873064216123661599999272421862673578297509717014222147486571025986910131121922125845464347580332182752070929362993682952930779248951597928790155524153296018780953941) (140161139951162751422420845037518951907796150483033236793248691389922438800573338526878266673122111655398891550211541581986322217073256583410672876097896448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (546187804365921244252081051255732727893567772657266895725836492106482916625231521088195198180224130523970043291067307544272472941641862899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1272464134072990763943864588797069026109690530639801379252965712752201828465367870295756756320655336373779637282723960397167877100344650174947443478157817020416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (293939214970860866471032720012122945031338512577794118607435079645758622375499978038319810710071382702343096212309234851745779610179614190412859443454455731716096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-220581763293947006886887556920449813922706809417519825029947397915068574420584385334285235549359826743521423572623493146113664424433581880 : Int) * 1272464134072990763943864588797069026109690530639801379252965712752201828465367870295756756320655336373779637282723960397167877100344650174947443478157817020416 + (2064520561763822203432814799828082268377749978188898365361534146090457463581047505844355941772433973618091147919663022821967037087629321560826416015625 : Int) * 546187804365921244252081051255732727893567772657266895725836492106482916625231521088195198180224130523970043291067307544272472941641862899) * (293939214970860866471032720012122945031338512577794118607435079645758622375499978038319810710071382702343096212309234851745779610179614190412859443454455731716096 : Int) = (-118709406472930796541543620921389610757858454454716381099043771714421487995165212695321754564409955263360402788170372652400822974903933731970326367161875653458145 : Int) * 546187804365921244252081051255732727893567772657266895725836492106482916625231521088195198180224130523970043291067307544272472941641862899 * 1272464134072990763943864588797069026109690530639801379252965712752201828465367870295756756320655336373779637282723960397167877100344650174947443478157817020416 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P08LogY) * q11EdgeS001G027082P08LogP6) / ((1 : Rat) - (q11EdgeS001G027082P08LogY ^ 2))))) = N3.frac (-118709406472930796541543620921389610757858454454716381099043771714421487995165212695321754564409955263360402788170372652400822974903933731970326367161875653458145) (293939214970860866471032720012122945031338512577794118607435079645758622375499978038319810710071382702343096212309234851745779610179614190412859443454455731716096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (293939214970860866471032720012122945031338512577794118607435079645758622375499978038319810710071382702343096212309234851745779610179614190412859443454455731716096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734187462231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (293939214970860866471032720012122945031338512577794118607435079645758622375499978038319810710071382702343096212309234851745779610179614190412859443454455731716096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-118709406472930796541543620921389610757858454454716381099043771714421487995165212695321754564409955263360402788170372652400822974903933731970326367161875653458145 : Int) * 734187462231 + (1 : Int) * 293939214970860866471032720012122945031338512577794118607435079645758622375499978038319810710071382702343096212309234851745779610179614190412859443454455731716096) * (293939214970860866471032720012122945031338512577794118607435079645758622375499978038319810710071382702343096212309234851745779610179614190412859443454455731716096 : Int) = (-118709406472530436646977105250183327477630670467717812044780727561438292702861732157467791629540257947887626023660422925677607905918346644030503994008472645269729 : Int) * 293939214970860866471032720012122945031338512577794118607435079645758622375499978038319810710071382702343096212309234851745779610179614190412859443454455731716096 * 734187462231 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P08LogY) * q11EdgeS001G027082P08LogP6) / ((1 : Rat) - (q11EdgeS001G027082P08LogY ^ 2))))) + ((q11EdgeS001G027082P08LogUp - q11EdgeS001G027082P08LogDown) / q11EdgeS001G027082P08LogDown)) = N3.frac (-118709406472530436646977105250183327477630670467717812044780727561438292702861732157467791629540257947887626023660422925677607905918346644030503994008472645269729) (293939214970860866471032720012122945031338512577794118607435079645758622375499978038319810710071382702343096212309234851745779610179614190412859443454455731716096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G027082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (293939214970860866471032720012122945031338512577794118607435079645758622375499978038319810710071382702343096212309234851745779610179614190412859443454455731716096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (140161139951162751422420845037518951907796150483033236793248691389922438800573338526878266673122111655398891550211541581986322217073256583410672876097896448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-118709406472530436646977105250183327477630670467717812044780727561438292702861732157467791629540257947887626023660422925677607905918346644030503994008472645269729 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 293939214970860866471032720012122945031338512577794118607435079645758622375499978038319810710071382702343096212309234851745779610179614190412859443454455731716096) * (140161139951162751422420845037518951907796150483033236793248691389922438800573338526878266673122111655398891550211541581986322217073256583410672876097896448000000000000000000000 : Int) = (40547242946875305078849068662595394051230895193865280638037317975824128296371824430106292003344874210277739135981084109289806192941080163402467754061195828359302517173687444139 : Int) * 293939214970860866471032720012122945031338512577794118607435079645758622375499978038319810710071382702343096212309234851745779610179614190412859443454455731716096 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P08LogY) * q11EdgeS001G027082P08LogP6) / ((1 : Rat) - (q11EdgeS001G027082P08LogY ^ 2))))) + ((q11EdgeS001G027082P08LogUp - q11EdgeS001G027082P08LogDown) / q11EdgeS001G027082P08LogDown)) + ((q11EdgeS001G027082P08LogK : Rat) * L2.hi)) = N3.frac (40547242946875305078849068662595394051230895193865280638037317975824128296371824430106292003344874210277739135981084109289806192941080163402467754061195828359302517173687444139) (140161139951162751422420845037518951907796150483033236793248691389922438800573338526878266673122111655398891550211541581986322217073256583410672876097896448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (140161139951162751422420845037518951907796150483033236793248691389922438800573338526878266673122111655398891550211541581986322217073256583410672876097896448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318077925233 : Int) * 140161139951162751422420845037518951907796150483033236793248691389922438800573338526878266673122111655398891550211541581986322217073256583410672876097896448000000000000000000000 ≤ (40547242491873064216123661599999272421862673578297509717014222147486571025986910131121922125845464347580332182752070929362993682952930779248951597928790155524153296018780953941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109552369083762683019952356229387332861778767984542576826589717405721385652906525960286143229578397881266430330198361329108079859941858962432554859165716605765426934854992265216 rfl
  have hInt115 : (40547242491873064216123661599999272421862673578297509717014222147486571025986910131121922125845464347580332182752070929362993682952930779248951597928790155524153296018780953941 : Int) * 1099511627776 < ((318077925233 : Int)+1) * 140161139951162751422420845037518951907796150483033236793248691389922438800573338526878266673122111655398891550211541581986322217073256583410672876097896448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30608770867400068402468488808131619046017382498490659966658973984201053147666812566592123443543713774132461220013180252878242357131397620978118016932179842234573065145007734783 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082P08LogY) * q11EdgeS001G027082P08LogP6) / ((1 : Rat) - (q11EdgeS001G027082P08LogY ^ 2))))) + ((q11EdgeS001G027082P08LogK : Rat) * L2.lo))) = N3.frac (318077925233) 1099511627776 := root129_rdn_cert (318077925233 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (140161139951162751422420845037518951907796150483033236793248691389922438800573338526878266673122111655398891550211541581986322217073256583410672876097896448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318077928804 : Int)-1) * 140161139951162751422420845037518951907796150483033236793248691389922438800573338526878266673122111655398891550211541581986322217073256583410672876097896448000000000000000000000 < (40547242946875305078849068662595394051230895193865280638037317975824128296371824430106292003344874210277739135981084109289806192941080163402467754061195828359302517173687444139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14537236135574988084803989457863737048749851373870058435024117739155346556650452595911974797454369386356576846482505042168152748900344889386313111426822305655276621524960804863 rfl
  have hInt119 : (40547242946875305078849068662595394051230895193865280638037317975824128296371824430106292003344874210277739135981084109289806192941080163402467754061195828359302517173687444139 : Int) * 1099511627776 ≤ (318077928804 : Int) * 140161139951162751422420845037518951907796150483033236793248691389922438800573338526878266673122111655398891550211541581986322217073256583410672876097896448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125623903815587763337616855579655214859046299109163178358224573650767092243922885930966291875667742269042314703729036539818169468172911694024359764671074142344723378475039195136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P08LogY) * q11EdgeS001G027082P08LogP6) / ((1 : Rat) - (q11EdgeS001G027082P08LogY ^ 2))))) + ((q11EdgeS001G027082P08LogUp - q11EdgeS001G027082P08LogDown) / q11EdgeS001G027082P08LogDown)) + ((q11EdgeS001G027082P08LogK : Rat) * L2.hi))) = N3.frac (318077928804) 1099511627776 := root129_rup_cert (318077928804 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G027082P08LogPositive.lo = N3.frac (318077925233) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G027082P08LogPositive.hi = N3.frac (79519482201) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318077925233 : Int) * 1099511627776 = (318077925233 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082P08LogY) * q11EdgeS001G027082P08LogP6) / ((1 : Rat) - (q11EdgeS001G027082P08LogY ^ 2))))) + ((q11EdgeS001G027082P08LogK : Rat) * L2.lo))) = q11EdgeS001G027082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318077928804 : Int) * 274877906944 = (79519482201 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G027082P08LogY * q11EdgeS001G027082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P08LogY) * q11EdgeS001G027082P08LogP6) / ((1 : Rat) - (q11EdgeS001G027082P08LogY ^ 2))))) + ((q11EdgeS001G027082P08LogUp - q11EdgeS001G027082P08LogDown) / q11EdgeS001G027082P08LogDown)) + ((q11EdgeS001G027082P08LogK : Rat) * L2.hi))) = q11EdgeS001G027082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G027082P08LogValue : QI := ⟨((318077925233 : Rat) / 1099511627776), ((79519482201 : Rat) / 274877906944)⟩
theorem q11EdgeS001G027082P08LogValue_exact : logI q11EdgeS001G027082P08LogArgument = q11EdgeS001G027082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G027082P08LogArgument q11EdgeS001G027082P08LogK q11EdgeS001G027082P08LogPositive q11EdgeS001G027082P08LogValue q11EdgeS001G027082P08LogK_exact q11EdgeS001G027082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P08LogArgument = N3.frac (131119208007599473526255267269894080929441) (98181391841682553141533422393886025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98181391841682553141533422393886025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98181391841682553141533422393886024999999 rfl
  have hInt7 : (0 : Int) * 98181391841682553141533422393886025000000 < (131119208007599473526255267269894080929441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131119208007599473526255267269894080929440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G027082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082P08LogPositive.lo = N3.frac (318077925233) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G027082P08LogPositive.hi = N3.frac (79519482201) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G027082P08LogValue.lo = N3.frac (318077925233) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G027082P08LogValue.hi = N3.frac (79519482201) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (318077925233 : Int) * 1099511627776 = (318077925233 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G027082P08LogPositive.lo = q11EdgeS001G027082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79519482201 : Int) * 274877906944 = (79519482201 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G027082P08LogPositive.hi = q11EdgeS001G027082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G027082P08AtanMagnitude : Rat := ((360200091615001650479 : Rat) / 37082367887500000000)
def q11EdgeS001G027082P08AtanReduced : Rat := ((37082367887500000000 : Rat) / 360200091615001650479)
def q11EdgeS001G027082P08AtanRatio : Rat := ((37082367887500000000 : Rat) / 360200091615001650479)
def q11EdgeS001G027082P08AtanDown : Rat := ((56597007645 : Rat) / 549755813888)
def q11EdgeS001G027082P08AtanUp : Rat := ((113194015291 : Rat) / 1099511627776)
def q11EdgeS001G027082P08AtanIndex : Nat := 0
theorem q11EdgeS001G027082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G027082P08AtanArgument = q11EdgeS001G027082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G027082P08AtanArgument = N3.frac (360200091615001650479) (37082367887500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt5 : (0 : Int) * 37082367887500000000 ≤ (360200091615001650479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360200091615001650479 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G027082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G027082P08AtanMagnitude = N3.frac (360200091615001650479) (37082367887500000000) := rfl
  have hInt8 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (360200091615001650479 : Int) * 37082367887500000000 = (360200091615001650479 : Int) * 37082367887500000000 := rfl
  have hBridge11 : q11EdgeS001G027082P08AtanArgument = q11EdgeS001G027082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G027082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G027082P08AtanMagnitude = q11EdgeS001G027082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G027082P08AtanMagnitude = N3.frac (360200091615001650479) (37082367887500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt5 : (1 : Int) * 37082367887500000000 < (360200091615001650479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 323117723727501650478 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G027082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (360200091615001650479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (360200091615001650479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 37082367887500000000 * (360200091615001650479 : Int) = (37082367887500000000 : Int) * 1 * (360200091615001650479 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G027082P08AtanMagnitude) = N3.frac (37082367887500000000) (360200091615001650479) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G027082P08AtanReduced = N3.frac (37082367887500000000) (360200091615001650479) := rfl
  have hInt14 : (360200091615001650479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (360200091615001650479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (37082367887500000000 : Int) * 360200091615001650479 = (37082367887500000000 : Int) * 360200091615001650479 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G027082P08AtanMagnitude) = q11EdgeS001G027082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G027082P08AtanIndex_exact : atIdx q11EdgeS001G027082P08AtanReduced = q11EdgeS001G027082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G027082P08AtanReduced = N3.frac (37082367887500000000) (360200091615001650479) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (360200091615001650479 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360200091615001650478 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (37082367887500000000 : Int) * 8 < (1 : Int) * 360200091615001650479 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63541148515001650478 rfl
  have hBridge13 : q11EdgeS001G027082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G027082P08AtanIndex]
theorem q11EdgeS001G027082P08AtanRatio_exact : (q11EdgeS001G027082P08AtanReduced - (q11EdgeS001G027082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G027082P08AtanReduced * ((q11EdgeS001G027082P08AtanIndex : Rat) / 4)) = q11EdgeS001G027082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G027082P08AtanReduced = N3.frac (37082367887500000000) (360200091615001650479) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G027082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G027082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G027082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G027082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (360200091615001650479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (360200091615001650479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((37082367887500000000 : Int) * 1 - (0 : Int) * 360200091615001650479) * (360200091615001650479 : Int) = (37082367887500000000 : Int) * 360200091615001650479 * 1 := rfl
  have hBridge16 : (q11EdgeS001G027082P08AtanReduced - ((q11EdgeS001G027082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (37082367887500000000) (360200091615001650479) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (360200091615001650479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37082367887500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 360200091615001650479 * 1 := rfl
  have hBridge22 : (q11EdgeS001G027082P08AtanReduced * ((q11EdgeS001G027082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G027082P08AtanReduced * ((q11EdgeS001G027082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (360200091615001650479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (360200091615001650479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (37082367887500000000 : Int) * 1 * (360200091615001650479 : Int) = (37082367887500000000 : Int) * 360200091615001650479 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082P08AtanReduced - ((q11EdgeS001G027082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082P08AtanReduced * ((q11EdgeS001G027082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (37082367887500000000) (360200091615001650479) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G027082P08AtanRatio = N3.frac (37082367887500000000) (360200091615001650479) := rfl
  have hInt35 : (360200091615001650479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (360200091615001650479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (37082367887500000000 : Int) * 360200091615001650479 = (37082367887500000000 : Int) * 360200091615001650479 := rfl
  have hBridge38 : ((q11EdgeS001G027082P08AtanReduced - ((q11EdgeS001G027082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082P08AtanReduced * ((q11EdgeS001G027082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G027082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G027082P08AtanDown_exact : rdn q11EdgeS001G027082P08AtanRatio = q11EdgeS001G027082P08AtanDown := by
  have hBridge1 : q11EdgeS001G027082P08AtanRatio = N3.frac (37082367887500000000) (360200091615001650479) := rfl
  have hInt2 : 0 < (360200091615001650479 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (113194015290 : Int) * 360200091615001650479 ≤ (37082367887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45697825504838176090 rfl
  have hInt4 : (37082367887500000000 : Int) * 1099511627776 < ((113194015290 : Int)+1) * 360200091615001650479 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314502266110163474388 rfl
  have hBridge5 : (rdn q11EdgeS001G027082P08AtanRatio) = N3.frac (113194015290) 1099511627776 := root129_rdn_cert (113194015290 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082P08AtanDown = N3.frac (56597007645) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (113194015290 : Int) * 549755813888 = (56597007645 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G027082P08AtanRatio) = q11EdgeS001G027082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G027082P08AtanUp_exact : rup q11EdgeS001G027082P08AtanRatio = q11EdgeS001G027082P08AtanUp := by
  have hBridge1 : q11EdgeS001G027082P08AtanRatio = N3.frac (37082367887500000000) (360200091615001650479) := rfl
  have hInt2 : 0 < (360200091615001650479 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((113194015291 : Int)-1) * 360200091615001650479 < (37082367887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45697825504838176089 rfl
  have hInt4 : (37082367887500000000 : Int) * 1099511627776 ≤ (113194015291 : Int) * 360200091615001650479 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314502266110163474389 rfl
  have hBridge5 : (rup q11EdgeS001G027082P08AtanRatio) = N3.frac (113194015291) 1099511627776 := root129_rup_cert (113194015291 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082P08AtanUp = N3.frac (113194015291) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (113194015291 : Int) * 1099511627776 = (113194015291 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G027082P08AtanRatio) = q11EdgeS001G027082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G027082P08AtanH0 : Rat := ((193491430369405979488871806475046163484227654212303395130346205483735213912923948151793209434199662116927189524147450273 : Rat) / (77 * 2 ^ 390))
def q11EdgeS001G027082P08AtanH1 : Rat := ((638410001719721040182473434710153765433916422742596364383920395124966513401269267893701039590197 : Rat) / (231 * 2 ^ 312))
def q11EdgeS001G027082P08AtanH2 : Rat := ((2109776680541155302978531891674596871110686809583305619511945531153494293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G027082P08AtanH3 : Rat := ((996571445004939305540253298776350819681027794871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G027082P08AtanH4 : Rat := ((3295717012470916534427759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G027082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082P08AtanP1 : Rat := ((3203221274368188446025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G027082P08AtanP2 : Rat := ((10260626532564961202432124203486304338300625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G027082P08AtanP3 : Rat := ((32867057197458781648883177912105534285104468289185373008036265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G027082P08AtanP4 : Rat := ((105280456840776058830770534223075434007404754840611944433146191814503758727312875390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G027082P08AtanP5 : Rat := ((337236599127575750117607158991625673368255208977741454614720760753196847574120481287691919470298683603515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G027082P08AtanP6 : Rat := ((1080243448821027102198765239817951235638312084324769332852705269402921507650183373359097881816595933241694944649987815195556640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G027082P08AtanH6_exact : hsum (-q11EdgeS001G027082P08AtanDown ^ 2) 6 0 = q11EdgeS001G027082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G027082P08AtanDown = N3.frac (56597007645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56597007645 : Int) * (56597007645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3203221274368188446025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanDown) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P08AtanDown ^ 2) = (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanDown) := pow_two q11EdgeS001G027082P08AtanDown
  have hBridge8 : (q11EdgeS001G027082P08AtanDown ^ 2) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P08AtanDown ^ 2)) = N3.frac (-3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G027082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G027082P08AtanH5_exact : hsum (-q11EdgeS001G027082P08AtanDown ^ 2) 5 1 = q11EdgeS001G027082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G027082P08AtanDown = N3.frac (56597007645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56597007645 : Int) * (56597007645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3203221274368188446025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanDown) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P08AtanDown ^ 2) = (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanDown) := pow_two q11EdgeS001G027082P08AtanDown
  have hBridge8 : (q11EdgeS001G027082P08AtanDown ^ 2) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P08AtanDown ^ 2)) = N3.frac (-3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3203221274368188446025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P08AtanDown ^ 2)) * q11EdgeS001G027082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082P08AtanDown ^ 2)) * q11EdgeS001G027082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082P08AtanDown ^ 2)) * q11EdgeS001G027082P08AtanH6)) = q11EdgeS001G027082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P08AtanDown ^ 2) 5 0 q11EdgeS001G027082P08AtanH6 q11EdgeS001G027082P08AtanH5 q11EdgeS001G027082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ce7c0132a5200f68 : q11EdgeS001G027082P08AtanH4 = N3.frac (3295717012470916534427759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G027082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P08AtanH4_exact : hsum (-q11EdgeS001G027082P08AtanDown ^ 2) 4 2 = q11EdgeS001G027082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G027082P08AtanDown = N3.frac (56597007645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56597007645 : Int) * (56597007645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3203221274368188446025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanDown) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P08AtanDown ^ 2) = (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanDown) := pow_two q11EdgeS001G027082P08AtanDown
  have hBridge8 : (q11EdgeS001G027082P08AtanDown ^ 2) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P08AtanDown ^ 2)) = N3.frac (-3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P08AtanH4 = N3.frac (3295717012470916534427759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ce7c0132a5200f68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3203221274368188446025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3203221274368188446025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P08AtanDown ^ 2)) * q11EdgeS001G027082P08AtanH5) = N3.frac (-3203221274368188446025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3203221274368188446025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3295717012470916534427759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082P08AtanDown ^ 2)) * q11EdgeS001G027082P08AtanH5)) = N3.frac (3295717012470916534427759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3295717012470916534427759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3295717012470916534427759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082P08AtanDown ^ 2)) * q11EdgeS001G027082P08AtanH5)) = q11EdgeS001G027082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P08AtanDown ^ 2) 4 1 q11EdgeS001G027082P08AtanH5 q11EdgeS001G027082P08AtanH4 q11EdgeS001G027082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_65610956d3966e5c : q11EdgeS001G027082P08AtanH3 = N3.frac (996571445004939305540253298776350819681027794871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G027082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P08AtanH3_exact : hsum (-q11EdgeS001G027082P08AtanDown ^ 2) 3 3 = q11EdgeS001G027082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G027082P08AtanDown = N3.frac (56597007645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56597007645 : Int) * (56597007645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3203221274368188446025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanDown) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P08AtanDown ^ 2) = (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanDown) := pow_two q11EdgeS001G027082P08AtanDown
  have hBridge8 : (q11EdgeS001G027082P08AtanDown ^ 2) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P08AtanDown ^ 2)) = N3.frac (-3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P08AtanH3 = N3.frac (996571445004939305540253298776350819681027794871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_65610956d3966e5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P08AtanH4 = N3.frac (3295717012470916534427759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ce7c0132a5200f68
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3203221274368188446025 : Int) * (3295717012470916534427759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1172990094293778674968574816584822333203689775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P08AtanDown ^ 2)) * q11EdgeS001G027082P08AtanH4) = N3.frac (-1172990094293778674968574816584822333203689775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1172990094293778674968574816584822333203689775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (996571445004939305540253298776350819681027794871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082P08AtanDown ^ 2)) * q11EdgeS001G027082P08AtanH4)) = N3.frac (996571445004939305540253298776350819681027794871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (996571445004939305540253298776350819681027794871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (996571445004939305540253298776350819681027794871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082P08AtanDown ^ 2)) * q11EdgeS001G027082P08AtanH4)) = q11EdgeS001G027082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P08AtanDown ^ 2) 3 2 q11EdgeS001G027082P08AtanH4 q11EdgeS001G027082P08AtanH3 q11EdgeS001G027082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c05793b2728537a1 : q11EdgeS001G027082P08AtanH2 = N3.frac (2109776680541155302978531891674596871110686809583305619511945531153494293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G027082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P08AtanH2_exact : hsum (-q11EdgeS001G027082P08AtanDown ^ 2) 2 4 = q11EdgeS001G027082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G027082P08AtanDown = N3.frac (56597007645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56597007645 : Int) * (56597007645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3203221274368188446025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanDown) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P08AtanDown ^ 2) = (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanDown) := pow_two q11EdgeS001G027082P08AtanDown
  have hBridge8 : (q11EdgeS001G027082P08AtanDown ^ 2) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P08AtanDown ^ 2)) = N3.frac (-3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P08AtanH2 = N3.frac (2109776680541155302978531891674596871110686809583305619511945531153494293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c05793b2728537a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P08AtanH3 = N3.frac (996571445004939305540253298776350819681027794871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_65610956d3966e5c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3203221274368188446025 : Int) * (996571445004939305540253298776350819681027794871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3192238854067668710274582781345393648850950769034687895622385955337775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P08AtanDown ^ 2)) * q11EdgeS001G027082P08AtanH3) = N3.frac (-3192238854067668710274582781345393648850950769034687895622385955337775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3192238854067668710274582781345393648850950769034687895622385955337775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2109776680541155302978531891674596871110686809583305619511945531153494293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082P08AtanDown ^ 2)) * q11EdgeS001G027082P08AtanH3)) = N3.frac (2109776680541155302978531891674596871110686809583305619511945531153494293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2109776680541155302978531891674596871110686809583305619511945531153494293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2109776680541155302978531891674596871110686809583305619511945531153494293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082P08AtanDown ^ 2)) * q11EdgeS001G027082P08AtanH3)) = q11EdgeS001G027082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P08AtanDown ^ 2) 2 3 q11EdgeS001G027082P08AtanH3 q11EdgeS001G027082P08AtanH2 q11EdgeS001G027082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6ccc6f01b177d15c : q11EdgeS001G027082P08AtanH1 = N3.frac (638410001719721040182473434710153765433916422742596364383920395124966513401269267893701039590197) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G027082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P08AtanH1_exact : hsum (-q11EdgeS001G027082P08AtanDown ^ 2) 1 5 = q11EdgeS001G027082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G027082P08AtanDown = N3.frac (56597007645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56597007645 : Int) * (56597007645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3203221274368188446025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanDown) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P08AtanDown ^ 2) = (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanDown) := pow_two q11EdgeS001G027082P08AtanDown
  have hBridge8 : (q11EdgeS001G027082P08AtanDown ^ 2) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P08AtanDown ^ 2)) = N3.frac (-3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P08AtanH1 = N3.frac (638410001719721040182473434710153765433916422742596364383920395124966513401269267893701039590197) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6ccc6f01b177d15c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P08AtanH2 = N3.frac (2109776680541155302978531891674596871110686809583305619511945531153494293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c05793b2728537a1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3203221274368188446025 : Int) * (2109776680541155302978531891674596871110686809583305619511945531153494293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-1351616309455065179301395949552277178809432290830200525571071159270171164563007514297675207065 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P08AtanDown ^ 2)) * q11EdgeS001G027082P08AtanH2) = N3.frac (-1351616309455065179301395949552277178809432290830200525571071159270171164563007514297675207065) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-1351616309455065179301395949552277178809432290830200525571071159270171164563007514297675207065 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (638410001719721040182473434710153765433916422742596364383920395124966513401269267893701039590197 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082P08AtanDown ^ 2)) * q11EdgeS001G027082P08AtanH2)) = N3.frac (638410001719721040182473434710153765433916422742596364383920395124966513401269267893701039590197) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (638410001719721040182473434710153765433916422742596364383920395124966513401269267893701039590197 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (638410001719721040182473434710153765433916422742596364383920395124966513401269267893701039590197 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082P08AtanDown ^ 2)) * q11EdgeS001G027082P08AtanH2)) = q11EdgeS001G027082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P08AtanDown ^ 2) 1 4 q11EdgeS001G027082P08AtanH2 q11EdgeS001G027082P08AtanH1 q11EdgeS001G027082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_534749eb29d11ebb : q11EdgeS001G027082P08AtanH0 = N3.frac (193491430369405979488871806475046163484227654212303395130346205483735213912923948151793209434199662116927189524147450273) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G027082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P08AtanH0_exact : hsum (-q11EdgeS001G027082P08AtanDown ^ 2) 0 6 = q11EdgeS001G027082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G027082P08AtanDown = N3.frac (56597007645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56597007645 : Int) * (56597007645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3203221274368188446025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanDown) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P08AtanDown ^ 2) = (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanDown) := pow_two q11EdgeS001G027082P08AtanDown
  have hBridge8 : (q11EdgeS001G027082P08AtanDown ^ 2) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P08AtanDown ^ 2)) = N3.frac (-3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P08AtanH0 = N3.frac (193491430369405979488871806475046163484227654212303395130346205483735213912923948151793209434199662116927189524147450273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_534749eb29d11ebb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P08AtanH1 = N3.frac (638410001719721040182473434710153765433916422742596364383920395124966513401269267893701039590197) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6ccc6f01b177d15c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3203221274368188446025 : Int) * (638410001719721040182473434710153765433916422742596364383920395124966513401269267893701039590197 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-681656166426014069239303138461565347205300912550326049302984412387702977014305741256294669873202160967873212084538975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P08AtanDown ^ 2)) * q11EdgeS001G027082P08AtanH1) = N3.frac (-681656166426014069239303138461565347205300912550326049302984412387702977014305741256294669873202160967873212084538975) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-681656166426014069239303138461565347205300912550326049302984412387702977014305741256294669873202160967873212084538975 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193491430369405979488871806475046163484227654212303395130346205483735213912923948151793209434199662116927189524147450273 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082P08AtanDown ^ 2)) * q11EdgeS001G027082P08AtanH1)) = N3.frac (193491430369405979488871806475046163484227654212303395130346205483735213912923948151793209434199662116927189524147450273) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193491430369405979488871806475046163484227654212303395130346205483735213912923948151793209434199662116927189524147450273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193491430369405979488871806475046163484227654212303395130346205483735213912923948151793209434199662116927189524147450273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082P08AtanDown ^ 2)) * q11EdgeS001G027082P08AtanH1)) = q11EdgeS001G027082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P08AtanDown ^ 2) 0 5 q11EdgeS001G027082P08AtanH1 q11EdgeS001G027082P08AtanH0 q11EdgeS001G027082P08AtanH1_exact hBridge33
theorem q11EdgeS001G027082P08AtanP0_exact : (q11EdgeS001G027082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G027082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G027082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0991944a0123ade6 : q11EdgeS001G027082P08AtanP1 = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G027082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P08AtanP1_exact : (q11EdgeS001G027082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G027082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G027082P08AtanP1 = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0991944a0123ade6
  have hBridge2 : q11EdgeS001G027082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082P08AtanDown = N3.frac (56597007645) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56597007645 : Int) * (56597007645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3203221274368188446025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanDown) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P08AtanDown ^ 2) = (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanDown) := pow_two q11EdgeS001G027082P08AtanDown
  have hBridge10 : (q11EdgeS001G027082P08AtanDown ^ 2) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3203221274368188446025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3203221274368188446025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P08AtanP0 * (q11EdgeS001G027082P08AtanDown ^ 2)) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3203221274368188446025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3203221274368188446025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P08AtanP0 * (q11EdgeS001G027082P08AtanDown ^ 2)) = q11EdgeS001G027082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P08AtanDown ^ 2) 0 q11EdgeS001G027082P08AtanP0 q11EdgeS001G027082P08AtanP1 q11EdgeS001G027082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c64ab249173a79d2 : q11EdgeS001G027082P08AtanP2 = N3.frac (10260626532564961202432124203486304338300625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G027082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P08AtanP2_exact : (q11EdgeS001G027082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G027082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G027082P08AtanP2 = N3.frac (10260626532564961202432124203486304338300625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c64ab249173a79d2
  have hBridge2 : q11EdgeS001G027082P08AtanP1 = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0991944a0123ade6
  have hBridge3 : q11EdgeS001G027082P08AtanDown = N3.frac (56597007645) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56597007645 : Int) * (56597007645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3203221274368188446025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanDown) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P08AtanDown ^ 2) = (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanDown) := pow_two q11EdgeS001G027082P08AtanDown
  have hBridge10 : (q11EdgeS001G027082P08AtanDown ^ 2) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3203221274368188446025 : Int) * (3203221274368188446025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10260626532564961202432124203486304338300625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P08AtanP1 * (q11EdgeS001G027082P08AtanDown ^ 2)) = N3.frac (10260626532564961202432124203486304338300625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10260626532564961202432124203486304338300625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10260626532564961202432124203486304338300625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P08AtanP1 * (q11EdgeS001G027082P08AtanDown ^ 2)) = q11EdgeS001G027082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P08AtanDown ^ 2) 1 q11EdgeS001G027082P08AtanP1 q11EdgeS001G027082P08AtanP2 q11EdgeS001G027082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_823e9d275678545f : q11EdgeS001G027082P08AtanP3 = N3.frac (32867057197458781648883177912105534285104468289185373008036265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G027082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P08AtanP3_exact : (q11EdgeS001G027082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G027082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G027082P08AtanP3 = N3.frac (32867057197458781648883177912105534285104468289185373008036265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_823e9d275678545f
  have hBridge2 : q11EdgeS001G027082P08AtanP2 = N3.frac (10260626532564961202432124203486304338300625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c64ab249173a79d2
  have hBridge3 : q11EdgeS001G027082P08AtanDown = N3.frac (56597007645) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56597007645 : Int) * (56597007645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3203221274368188446025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanDown) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P08AtanDown ^ 2) = (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanDown) := pow_two q11EdgeS001G027082P08AtanDown
  have hBridge10 : (q11EdgeS001G027082P08AtanDown ^ 2) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10260626532564961202432124203486304338300625 : Int) * (3203221274368188446025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (32867057197458781648883177912105534285104468289185373008036265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P08AtanP2 * (q11EdgeS001G027082P08AtanDown ^ 2)) = N3.frac (32867057197458781648883177912105534285104468289185373008036265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32867057197458781648883177912105534285104468289185373008036265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (32867057197458781648883177912105534285104468289185373008036265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P08AtanP2 * (q11EdgeS001G027082P08AtanDown ^ 2)) = q11EdgeS001G027082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P08AtanDown ^ 2) 2 q11EdgeS001G027082P08AtanP2 q11EdgeS001G027082P08AtanP3 q11EdgeS001G027082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d9ce70eac0cad5b9 : q11EdgeS001G027082P08AtanP4 = N3.frac (105280456840776058830770534223075434007404754840611944433146191814503758727312875390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G027082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P08AtanP4_exact : (q11EdgeS001G027082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G027082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G027082P08AtanP4 = N3.frac (105280456840776058830770534223075434007404754840611944433146191814503758727312875390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d9ce70eac0cad5b9
  have hBridge2 : q11EdgeS001G027082P08AtanP3 = N3.frac (32867057197458781648883177912105534285104468289185373008036265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_823e9d275678545f
  have hBridge3 : q11EdgeS001G027082P08AtanDown = N3.frac (56597007645) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56597007645 : Int) * (56597007645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3203221274368188446025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanDown) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P08AtanDown ^ 2) = (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanDown) := pow_two q11EdgeS001G027082P08AtanDown
  have hBridge10 : (q11EdgeS001G027082P08AtanDown ^ 2) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32867057197458781648883177912105534285104468289185373008036265625 : Int) * (3203221274368188446025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (105280456840776058830770534223075434007404754840611944433146191814503758727312875390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P08AtanP3 * (q11EdgeS001G027082P08AtanDown ^ 2)) = N3.frac (105280456840776058830770534223075434007404754840611944433146191814503758727312875390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105280456840776058830770534223075434007404754840611944433146191814503758727312875390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (105280456840776058830770534223075434007404754840611944433146191814503758727312875390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P08AtanP3 * (q11EdgeS001G027082P08AtanDown ^ 2)) = q11EdgeS001G027082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P08AtanDown ^ 2) 3 q11EdgeS001G027082P08AtanP3 q11EdgeS001G027082P08AtanP4 q11EdgeS001G027082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b66f14c4a7da0c7f : q11EdgeS001G027082P08AtanP5 = N3.frac (337236599127575750117607158991625673368255208977741454614720760753196847574120481287691919470298683603515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G027082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P08AtanP5_exact : (q11EdgeS001G027082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G027082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G027082P08AtanP5 = N3.frac (337236599127575750117607158991625673368255208977741454614720760753196847574120481287691919470298683603515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b66f14c4a7da0c7f
  have hBridge2 : q11EdgeS001G027082P08AtanP4 = N3.frac (105280456840776058830770534223075434007404754840611944433146191814503758727312875390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d9ce70eac0cad5b9
  have hBridge3 : q11EdgeS001G027082P08AtanDown = N3.frac (56597007645) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56597007645 : Int) * (56597007645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3203221274368188446025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanDown) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P08AtanDown ^ 2) = (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanDown) := pow_two q11EdgeS001G027082P08AtanDown
  have hBridge10 : (q11EdgeS001G027082P08AtanDown ^ 2) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (105280456840776058830770534223075434007404754840611944433146191814503758727312875390625 : Int) * (3203221274368188446025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (337236599127575750117607158991625673368255208977741454614720760753196847574120481287691919470298683603515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P08AtanP4 * (q11EdgeS001G027082P08AtanDown ^ 2)) = N3.frac (337236599127575750117607158991625673368255208977741454614720760753196847574120481287691919470298683603515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (337236599127575750117607158991625673368255208977741454614720760753196847574120481287691919470298683603515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (337236599127575750117607158991625673368255208977741454614720760753196847574120481287691919470298683603515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P08AtanP4 * (q11EdgeS001G027082P08AtanDown ^ 2)) = q11EdgeS001G027082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P08AtanDown ^ 2) 4 q11EdgeS001G027082P08AtanP4 q11EdgeS001G027082P08AtanP5 q11EdgeS001G027082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7a145983356b7cde : q11EdgeS001G027082P08AtanP6 = N3.frac (1080243448821027102198765239817951235638312084324769332852705269402921507650183373359097881816595933241694944649987815195556640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G027082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P08AtanP6_exact : (q11EdgeS001G027082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G027082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G027082P08AtanP6 = N3.frac (1080243448821027102198765239817951235638312084324769332852705269402921507650183373359097881816595933241694944649987815195556640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7a145983356b7cde
  have hBridge2 : q11EdgeS001G027082P08AtanP5 = N3.frac (337236599127575750117607158991625673368255208977741454614720760753196847574120481287691919470298683603515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b66f14c4a7da0c7f
  have hBridge3 : q11EdgeS001G027082P08AtanDown = N3.frac (56597007645) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56597007645 : Int) * (56597007645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3203221274368188446025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanDown) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P08AtanDown ^ 2) = (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanDown) := pow_two q11EdgeS001G027082P08AtanDown
  have hBridge10 : (q11EdgeS001G027082P08AtanDown ^ 2) = N3.frac (3203221274368188446025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (337236599127575750117607158991625673368255208977741454614720760753196847574120481287691919470298683603515625 : Int) * (3203221274368188446025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1080243448821027102198765239817951235638312084324769332852705269402921507650183373359097881816595933241694944649987815195556640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P08AtanP5 * (q11EdgeS001G027082P08AtanDown ^ 2)) = N3.frac (1080243448821027102198765239817951235638312084324769332852705269402921507650183373359097881816595933241694944649987815195556640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1080243448821027102198765239817951235638312084324769332852705269402921507650183373359097881816595933241694944649987815195556640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1080243448821027102198765239817951235638312084324769332852705269402921507650183373359097881816595933241694944649987815195556640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P08AtanP5 * (q11EdgeS001G027082P08AtanDown ^ 2)) = q11EdgeS001G027082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P08AtanDown ^ 2) 5 q11EdgeS001G027082P08AtanP5 q11EdgeS001G027082P08AtanP6 q11EdgeS001G027082P08AtanP5_exact hBridge19
def q11EdgeS001G027082P08AtanSeries : QI := ⟨((43026717916768242841614964444696963701733477742432581584240460445575523089014439899997106797906460370339586631878653868339006561208035830249634869109329495 : Rat) / (1001 * 2 ^ 507)), ((43026717917159112071716176350194263845942534523912806154679884516983100105403871585800277468074346405820512408535955292563767983869119320476877133952053673 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS001G027082P08AtanShifted : QI := ⟨((43026717916768242841614964444696963701733477742432581584240460445575523089014439899997106797906460370339586631878653868339006561208035830249634869109329495 : Rat) / (1001 * 2 ^ 507)), ((43026717917159112071716176350194263845942534523912806154679884516983100105403871585800277468074346405820512408535955292563767983869119320476877133952053673 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS001G027082P08AtanPositive : QI := ⟨((58725897696086620812179082039534183400052939411283683177388014422261366213932554232232842184686682429082707890178116634537853318350784964454721571826478562288624863639719 : Rat) / (95462799072265625 * 2 ^ 507)), ((58725897696123897006961174788609108295512525233279976978821147893920512145474379285243809231948547734250987912666230864070276859227227260875637862879895786810803932006233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G027082P08AtanValue : QI := ⟨((1614312185209 : Rat) / 1099511627776), ((1614312185211 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7051524c7331c1cd : q11EdgeS001G027082P08AtanSeries.lo = N3.frac (43026717916768242841614964444696963701733477742432581584240460445575523089014439899997106797906460370339586631878653868339006561208035830249634869109329495) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G027082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf1f19b44de6d1e1 : q11EdgeS001G027082P08AtanSeries.hi = N3.frac (43026717917159112071716176350194263845942534523912806154679884516983100105403871585800277468074346405820512408535955292563767983869119320476877133952053673) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G027082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P08AtanSeries_exact : atser q11EdgeS001G027082P08AtanRatio = q11EdgeS001G027082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G027082P08AtanRatio q11EdgeS001G027082P08AtanDown q11EdgeS001G027082P08AtanUp q11EdgeS001G027082P08AtanH0 q11EdgeS001G027082P08AtanP6 q11EdgeS001G027082P08AtanSeries
    q11EdgeS001G027082P08AtanDown_exact q11EdgeS001G027082P08AtanUp_exact q11EdgeS001G027082P08AtanH0_exact q11EdgeS001G027082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P08AtanDown = N3.frac (56597007645) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G027082P08AtanUp = N3.frac (113194015291) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G027082P08AtanH0 = N3.frac (193491430369405979488871806475046163484227654212303395130346205483735213912923948151793209434199662116927189524147450273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_534749eb29d11ebb
  have hBridge7 : q11EdgeS001G027082P08AtanP6 = N3.frac (1080243448821027102198765239817951235638312084324769332852705269402921507650183373359097881816595933241694944649987815195556640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7a145983356b7cde
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (56597007645 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56597007645 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G027082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (56597007645 : Int) * (193491430369405979488871806475046163484227654212303395130346205483735213912923948151793209434199662116927189524147450273 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (10951035963859255395240390823493148216444752382374151707251659963259702824985467057850623894806484401288145029406537155208238337085 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanH0) = N3.frac (10951035963859255395240390823493148216444752382374151707251659963259702824985467057850623894806484401288145029406537155208238337085) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (56597007645 : Int) * (1080243448821027102198765239817951235638312084324769332852705269402921507650183373359097881816595933241694944649987815195556640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (61138546731384837139895712587536844491658745491424854594326109791328933153812354367656752147477186521556118415113212225779766359483642578125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanP6) = N3.frac (61138546731384837139895712587536844491658745491424854594326109791328933153812354367656752147477186521556118415113212225779766359483642578125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (61138546731384837139895712587536844491658745491424854594326109791328933153812354367656752147477186521556118415113212225779766359483642578125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (61138546731384837139895712587536844491658745491424854594326109791328933153812354367656752147477186521556118415113212225779766359483642578125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanP6) / (13 : Rat)) = N3.frac (61138546731384837139895712587536844491658745491424854594326109791328933153812354367656752147477186521556118415113212225779766359483642578125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((10951035963859255395240390823493148216444752382374151707251659963259702824985467057850623894806484401288145029406537155208238337085 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (61138546731384837139895712587536844491658745491424854594326109791328933153812354367656752147477186521556118415113212225779766359483642578125 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (43026717916768242841614964444696963701733477742432581584240460445575523089014439899997106797906460370339586631878653868339006561208035830249634869109329495 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanH0) - ((q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanP6) / (13 : Rat))) = N3.frac (43026717916768242841614964444696963701733477742432581584240460445575523089014439899997106797906460370339586631878653868339006561208035830249634869109329495) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((10951035963859255395240390823493148216444752382374151707251659963259702824985467057850623894806484401288145029406537155208238337085 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (61138546731384837139895712587536844491658745491424854594326109791328933153812354367656752147477186521556118415113212225779766359483642578125 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (43026717916777658177811597709616507641471958416484297031046139873183049309922304555702793900479079510170298118602973510574933995890805914268995350066360745 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanH0) + ((q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanP6) / (13 : Rat))) = N3.frac (43026717916777658177811597709616507641471958416484297031046139873183049309922304555702793900479079510170298118602973510574933995890805914268995350066360745) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((113194015291 : Int) * 549755813888 - (56597007645 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G027082P08AtanUp - q11EdgeS001G027082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((43026717916777658177811597709616507641471958416484297031046139873183049309922304555702793900479079510170298118602973510574933995890805914268995350066360745 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (43026717917159112071716176350194263845942534523912806154679884516983100105403871585800277468074346405820512408535955292563767983869119320476877133952053673 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanH0) + ((q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G027082P08AtanUp - q11EdgeS001G027082P08AtanDown)) = N3.frac (43026717917159112071716176350194263845942534523912806154679884516983100105403871585800277468074346405820512408535955292563767983869119320476877133952053673) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G027082P08AtanSeries.lo = N3.frac (43026717916768242841614964444696963701733477742432581584240460445575523089014439899997106797906460370339586631878653868339006561208035830249634869109329495) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7051524c7331c1cd
  have hBridge52 : q11EdgeS001G027082P08AtanSeries.hi = N3.frac (43026717917159112071716176350194263845942534523912806154679884516983100105403871585800277468074346405820512408535955292563767983869119320476877133952053673) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bf1f19b44de6d1e1
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (43026717916768242841614964444696963701733477742432581584240460445575523089014439899997106797906460370339586631878653868339006561208035830249634869109329495 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (43026717916768242841614964444696963701733477742432581584240460445575523089014439899997106797906460370339586631878653868339006561208035830249634869109329495 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanH0) - ((q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanP6) / (13 : Rat))) = q11EdgeS001G027082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (43026717917159112071716176350194263845942534523912806154679884516983100105403871585800277468074346405820512408535955292563767983869119320476877133952053673 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (43026717917159112071716176350194263845942534523912806154679884516983100105403871585800277468074346405820512408535955292563767983869119320476877133952053673 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanH0) + ((q11EdgeS001G027082P08AtanDown * q11EdgeS001G027082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G027082P08AtanUp - q11EdgeS001G027082P08AtanDown)) = q11EdgeS001G027082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1a3e55d5c203967e : q11EdgeS001G027082P08AtanShifted.lo = N3.frac (43026717916768242841614964444696963701733477742432581584240460445575523089014439899997106797906460370339586631878653868339006561208035830249634869109329495) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G027082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1922c4a71760874 : q11EdgeS001G027082P08AtanShifted.hi = N3.frac (43026717917159112071716176350194263845942534523912806154679884516983100105403871585800277468074346405820512408535955292563767983869119320476877133952053673) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G027082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P08AtanShifted_exact : atanS q11EdgeS001G027082P08AtanReduced = q11EdgeS001G027082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G027082P08AtanReduced q11EdgeS001G027082P08AtanRatio q11EdgeS001G027082P08AtanIndex q11EdgeS001G027082P08AtanSeries q11EdgeS001G027082P08AtanShifted
    q11EdgeS001G027082P08AtanIndex_exact q11EdgeS001G027082P08AtanRatio_exact q11EdgeS001G027082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P08AtanSeries.lo = N3.frac (43026717916768242841614964444696963701733477742432581584240460445575523089014439899997106797906460370339586631878653868339006561208035830249634869109329495) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7051524c7331c1cd
  have hBridge5 : q11EdgeS001G027082P08AtanSeries.hi = N3.frac (43026717917159112071716176350194263845942534523912806154679884516983100105403871585800277468074346405820512408535955292563767983869119320476877133952053673) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bf1f19b44de6d1e1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (43026717916768242841614964444696963701733477742432581584240460445575523089014439899997106797906460370339586631878653868339006561208035830249634869109329495 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (43026717916768242841614964444696963701733477742432581584240460445575523089014439899997106797906460370339586631878653868339006561208035830249634869109329495 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G027082P08AtanSeries.lo) = N3.frac (43026717916768242841614964444696963701733477742432581584240460445575523089014439899997106797906460370339586631878653868339006561208035830249634869109329495) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (43026717917159112071716176350194263845942534523912806154679884516983100105403871585800277468074346405820512408535955292563767983869119320476877133952053673 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (43026717917159112071716176350194263845942534523912806154679884516983100105403871585800277468074346405820512408535955292563767983869119320476877133952053673 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G027082P08AtanSeries.hi) = N3.frac (43026717917159112071716176350194263845942534523912806154679884516983100105403871585800277468074346405820512408535955292563767983869119320476877133952053673) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G027082P08AtanShifted.lo = N3.frac (43026717916768242841614964444696963701733477742432581584240460445575523089014439899997106797906460370339586631878653868339006561208035830249634869109329495) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1a3e55d5c203967e
  have hBridge17 : q11EdgeS001G027082P08AtanShifted.hi = N3.frac (43026717917159112071716176350194263845942534523912806154679884516983100105403871585800277468074346405820512408535955292563767983869119320476877133952053673) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c1922c4a71760874
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (43026717916768242841614964444696963701733477742432581584240460445575523089014439899997106797906460370339586631878653868339006561208035830249634869109329495 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (43026717916768242841614964444696963701733477742432581584240460445575523089014439899997106797906460370339586631878653868339006561208035830249634869109329495 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G027082P08AtanSeries.lo) = q11EdgeS001G027082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (43026717917159112071716176350194263845942534523912806154679884516983100105403871585800277468074346405820512408535955292563767983869119320476877133952053673 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (43026717917159112071716176350194263845942534523912806154679884516983100105403871585800277468074346405820512408535955292563767983869119320476877133952053673 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G027082P08AtanSeries.hi) = q11EdgeS001G027082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G027082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2042d5439d6ee097 : q11EdgeS001G027082P08AtanPositive.lo = N3.frac (58725897696086620812179082039534183400052939411283683177388014422261366213932554232232842184686682429082707890178116634537853318350784964454721571826478562288624863639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G027082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7508f99cb307b40d : q11EdgeS001G027082P08AtanPositive.hi = N3.frac (58725897696123897006961174788609108295512525233279976978821147893920512145474379285243809231948547734250987912666230864070276859227227260875637862879895786810803932006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G027082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P08AtanPositive_exact : atanP q11EdgeS001G027082P08AtanMagnitude = q11EdgeS001G027082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G027082P08AtanMagnitude q11EdgeS001G027082P08AtanReduced q11EdgeS001G027082P08AtanShifted q11EdgeS001G027082P08AtanPositive
    q11EdgeS001G027082P08AtanReduced_exact q11EdgeS001G027082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P08AtanMagnitude = N3.frac (360200091615001650479) (37082367887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt7 : (1 : Int) * 37082367887500000000 < (360200091615001650479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 323117723727501650478 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G027082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G027082P08AtanShifted.lo = N3.frac (43026717916768242841614964444696963701733477742432581584240460445575523089014439899997106797906460370339586631878653868339006561208035830249634869109329495) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1a3e55d5c203967e
  have hBridge24 : q11EdgeS001G027082P08AtanShifted.hi = N3.frac (43026717917159112071716176350194263845942534523912806154679884516983100105403871585800277468074346405820512408535955292563767983869119320476877133952053673) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c1922c4a71760874
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (43026717917159112071716176350194263845942534523912806154679884516983100105403871585800277468074346405820512408535955292563767983869119320476877133952053673 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58725897696086620812179082039534183400052939411283683177388014422261366213932554232232842184686682429082707890178116634537853318350784964454721571826478562288624863639719 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082P08AtanShifted.hi) = N3.frac (58725897696086620812179082039534183400052939411283683177388014422261366213932554232232842184686682429082707890178116634537853318350784964454721571826478562288624863639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (43026717916768242841614964444696963701733477742432581584240460445575523089014439899997106797906460370339586631878653868339006561208035830249634869109329495 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58725897696123897006961174788609108295512525233279976978821147893920512145474379285243809231948547734250987912666230864070276859227227260875637862879895786810803932006233 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082P08AtanShifted.lo) = N3.frac (58725897696123897006961174788609108295512525233279976978821147893920512145474379285243809231948547734250987912666230864070276859227227260875637862879895786810803932006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G027082P08AtanPositive.lo = N3.frac (58725897696086620812179082039534183400052939411283683177388014422261366213932554232232842184686682429082707890178116634537853318350784964454721571826478562288624863639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2042d5439d6ee097
  have hBridge46 : q11EdgeS001G027082P08AtanPositive.hi = N3.frac (58725897696123897006961174788609108295512525233279976978821147893920512145474379285243809231948547734250987912666230864070276859227227260875637862879895786810803932006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7508f99cb307b40d
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (58725897696086620812179082039534183400052939411283683177388014422261366213932554232232842184686682429082707890178116634537853318350784964454721571826478562288624863639719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58725897696086620812179082039534183400052939411283683177388014422261366213932554232232842184686682429082707890178116634537853318350784964454721571826478562288624863639719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082P08AtanShifted.hi) = q11EdgeS001G027082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (58725897696123897006961174788609108295512525233279976978821147893920512145474379285243809231948547734250987912666230864070276859227227260875637862879895786810803932006233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58725897696123897006961174788609108295512525233279976978821147893920512145474379285243809231948547734250987912666230864070276859227227260875637862879895786810803932006233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082P08AtanShifted.lo) = q11EdgeS001G027082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G027082P08AtanValue_exact : atanI q11EdgeS001G027082P08AtanArgument = q11EdgeS001G027082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G027082P08AtanArgument q11EdgeS001G027082P08AtanMagnitude q11EdgeS001G027082P08AtanPositive q11EdgeS001G027082P08AtanValue
    q11EdgeS001G027082P08AtanMagnitude_exact q11EdgeS001G027082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P08AtanArgument = N3.frac (360200091615001650479) (37082367887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt7 : (0 : Int) * 37082367887500000000 ≤ (360200091615001650479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360200091615001650479 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G027082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082P08AtanPositive.lo = N3.frac (58725897696086620812179082039534183400052939411283683177388014422261366213932554232232842184686682429082707890178116634537853318350784964454721571826478562288624863639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2042d5439d6ee097
  have hBridge10 : q11EdgeS001G027082P08AtanPositive.hi = N3.frac (58725897696123897006961174788609108295512525233279976978821147893920512145474379285243809231948547734250987912666230864070276859227227260875637862879895786810803932006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7508f99cb307b40d
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1614312185209 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (58725897696086620812179082039534183400052939411283683177388014422261366213932554232232842184686682429082707890178116634537853318350784964454721571826478562288624863639719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14140513562207408086049410554518185503949451141454263937833637524636913578098941107898402130958425043255176522156205274480591264568584244582300757898931749133473697234944 rfl
  have hInt13 : (58725897696086620812179082039534183400052939411283683177388014422261366213932554232232842184686682429082707890178116634537853318350784964454721571826478562288624863639719 : Int) * 1099511627776 < ((1614312185209 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25857826263281337176196718431375695738346187140883478423894568767651049437050951829579055906373484884821453980916153503354204558215000697390134009153868250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G027082P08AtanPositive.lo) = N3.frac (1614312185209) 1099511627776 := root129_rdn_cert (1614312185209 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1614312185211 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (58725897696123897006961174788609108295512525233279976978821147893920512145474379285243809231948547734250987912666230864070276859227227260875637862879895786810803932006233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15127783338872698974980671560340143027569796312000026620322937859828876024854916285210789509261068243266908144906945295964538471282169332189224292503303023354471207927807 rfl
  have hInt17 : (58725897696123897006961174788609108295512525233279976978821147893920512145474379285243809231948547734250987912666230864070276859227227260875637862879895786810803932006233 : Int) * 1099511627776 ≤ (1614312185211 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24870556486616046287265457425553738214725841970337715741405268432459086990294976652266668528070841684809722358165413481870257351501415609783210474549496976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G027082P08AtanPositive.hi) = N3.frac (1614312185211) 1099511627776 := root129_rup_cert (1614312185211 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G027082P08AtanValue.lo = N3.frac (1614312185209) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G027082P08AtanValue.hi = N3.frac (1614312185211) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1614312185209 : Int) * 1099511627776 = (1614312185209 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G027082P08AtanPositive.lo) = q11EdgeS001G027082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1614312185211 : Int) * 1099511627776 = (1614312185211 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G027082P08AtanPositive.hi) = q11EdgeS001G027082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G027082P08 : EV := ⟨⟨((-890076666001 : Rat) / 1099511627776), ((-890076663947 : Rat) / 1099511627776)⟩, ⟨((318077925233 : Rat) / 2199023255552), ((79519482201 : Rat) / 549755813888)⟩, ⟨((1614312185209 : Rat) / 1099511627776), ((1614312185211 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G027082P08AtU_exact : edge q11EdgeS001G027082P08U q11EdgeS001G027082Y = q11EdgeS001G027082P08 := by
  refine q11Edge082_exact q11EdgeS001G027082P08U q11EdgeS001G027082Y q11EdgeS001G027082P08LogArgument q11EdgeS001G027082P08AtanArgument q11EdgeS001G027082P08LogValue q11EdgeS001G027082P08AtanValue q11EdgeS001G027082P08
    q11EdgeS001G027082P08LogArgument_exact q11EdgeS001G027082P08AtanArgument_exact q11EdgeS001G027082P08LogValue_exact q11EdgeS001G027082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P08U = N3.frac (360200091615001650479) (313339100403512605000) := rfl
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
  have hInt18 : (0 : Int) * 313339100403512605000 ≤ (360200091615001650479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360200091615001650479 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G027082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62667820080702521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62667820080702520 rfl
  have hInt22 : (0 : Int) * 62667820080702521 ≤ (7416473577500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7416473577500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G027082P08LogValue.lo = N3.frac (318077925233) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G027082P08LogValue.hi = N3.frac (79519482201) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (318077925233 : Int) * (2199023255552 : Int) = (318077925233 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P08LogValue.lo) = N3.frac (318077925233) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (79519482201 : Int) * (549755813888 : Int) = (79519482201 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P08LogValue.hi) = N3.frac (79519482201) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G027082P08AtanValue.lo = N3.frac (1614312185209) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G027082P08AtanValue.hi = N3.frac (1614312185211) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((318077925233 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880945330319 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1880945330319) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (360200091615001650479 : Int) * (-1880945330319 : Int) * (689039968661067285503368232960000 : Int) = (-677516680303713341635952839572801 : Int) * 313339100403512605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P08LogValue.lo) - (1 : Rat))) = N3.frac (-677516680303713341635952839572801) (689039968661067285503368232960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7416473577500000 : Int) * (1614312185209 : Int) * (2153249902065835267198025728 : Int) = (374140739607463587974921875 : Int) * 62667820080702521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G027082Y * q11EdgeS001G027082P08AtanValue.lo) = N3.frac (374140739607463587974921875) (2153249902065835267198025728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-677516680303713341635952839572801 : Int) * 2153249902065835267198025728 + (374140739607463587974921875 : Int) * 689039968661067285503368232960000) * (689039968661067285503368232960000 : Int) = (-557791643629324993483977839572801 : Int) * 689039968661067285503368232960000 * 2153249902065835267198025728 := rfl
  have hBridge57 : ((q11EdgeS001G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P08AtanValue.lo)) = N3.frac (-557791643629324993483977839572801) (689039968661067285503368232960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((79519482201 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470236331687 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P08LogValue.hi) - (1 : Rat)) = N3.frac (-470236331687) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172259992165266821375842058240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (360200091615001650479 : Int) * (-470236331687 : Int) * (172259992165266821375842058240000 : Int) = (-169379169754359703619695486428073 : Int) * 313339100403512605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P08LogValue.hi) - (1 : Rat))) = N3.frac (-169379169754359703619695486428073) (172259992165266821375842058240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7416473577500000 : Int) * (1614312185211 : Int) * (2153249902065835267198025728 : Int) = (374140739607927117573515625 : Int) * 62667820080702521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G027082Y * q11EdgeS001G027082P08AtanValue.hi) = N3.frac (374140739607927117573515625) (2153249902065835267198025728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172259992165266821375842058240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172259992165266821375842058240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-169379169754359703619695486428073 : Int) * 2153249902065835267198025728 + (374140739607927117573515625 : Int) * 172259992165266821375842058240000) * (172259992165266821375842058240000 : Int) = (-139447910585725534213814236428073 : Int) * 172259992165266821375842058240000 * 2153249902065835267198025728 := rfl
  have hBridge77 : ((q11EdgeS001G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P08AtanValue.hi)) = N3.frac (-139447910585725534213814236428073) (172259992165266821375842058240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (689039968661067285503368232960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-890076666001 : Int) * 689039968661067285503368232960000 ≤ (-557791643629324993483977839572801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 546669497480128084649263627239424 rfl
  have hInt80 : (-557791643629324993483977839572801 : Int) * 1099511627776 < ((-890076666001 : Int)+1) * 689039968661067285503368232960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142370471180939200854104605720575 rfl
  have hBridge81 : (rdn ((q11EdgeS001G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P08AtanValue.lo))) = N3.frac (-890076666001) 1099511627776 := root129_rdn_cert (-890076666001 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172259992165266821375842058240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-890076663947 : Int)-1) * 172259992165266821375842058240000 < (-139447910585725534213814236428073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96125734101443156896064158564351 rfl
  have hInt84 : (-139447910585725534213814236428073 : Int) * 1099511627776 ≤ (-890076663947 : Int) * 172259992165266821375842058240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76134258063823664479777899675648 rfl
  have hBridge85 : (rup ((q11EdgeS001G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P08AtanValue.hi))) = N3.frac (-890076663947) 1099511627776 := root129_rup_cert (-890076663947 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G027082P08.g.lo = N3.frac (-890076666001) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-890076666001 : Int) * 1099511627776 = (-890076666001 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P08AtanValue.lo))) = q11EdgeS001G027082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G027082P08.g.hi = N3.frac (-890076663947) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-890076663947 : Int) * 1099511627776 = (-890076663947 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P08AtanValue.hi))) = q11EdgeS001G027082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G027082P08.l.lo = N3.frac (318077925233) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (318077925233 : Int) * 2199023255552 = (318077925233 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P08LogValue.lo) = q11EdgeS001G027082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G027082P08.l.hi = N3.frac (79519482201) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (79519482201 : Int) * 549755813888 = (79519482201 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P08LogValue.hi) = q11EdgeS001G027082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G027082P08.a.lo = N3.frac (1614312185209) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1614312185209 : Int) * 1099511627776 = (1614312185209 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G027082P08AtanValue.lo = q11EdgeS001G027082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G027082P08.a.hi = N3.frac (1614312185211) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1614312185211 : Int) * 1099511627776 = (1614312185211 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G027082P08AtanValue.hi = q11EdgeS001G027082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G027082P08_exact : edge (q11EdgeS001G027082X - pinnedEdge 8) q11EdgeS001G027082Y = q11EdgeS001G027082P08 := by
  rw [q11EdgeS001G027082P08U_exact]
  exact q11EdgeS001G027082P08AtU_exact

end Li2Lean.P0.Q11Data
end
