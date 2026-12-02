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
def q11EdgeS001G027082P07U : Rat := ((49920934895680090763 : Rat) / 39167387550439075625)
def q11EdgeS001G027082P07LogArgument : Rat := ((2513585709735978494628044179465917922169 : Rat) / 1534084247526289892836459724904469140625)
def q11EdgeS001G027082P07AtanArgument : Rat := ((49920934895680090763 : Rat) / 4635295985937500000)
theorem q11EdgeS001G027082P07U_exact : q11EdgeS001G027082X - pinnedEdge 7 = q11EdgeS001G027082P07U := by
  have hBridge1 : q11EdgeS001G027082X = N3.frac (751873967119392406729) (313339100403512605000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39167387550439075625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751873967119392406729 : Int) * 32 - (36 : Int) * 313339100403512605000) * (39167387550439075625 : Int) = (49920934895680090763 : Int) * 313339100403512605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G027082X - pinnedEdge 7) = N3.frac (49920934895680090763) (39167387550439075625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G027082P07U = N3.frac (49920934895680090763) (39167387550439075625) := rfl
  have hInt9 : (39167387550439075625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39167387550439075625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49920934895680090763 : Int) * 39167387550439075625 = (49920934895680090763 : Int) * 39167387550439075625 := rfl
  have hBridge12 : (q11EdgeS001G027082X - pinnedEdge 7) = q11EdgeS001G027082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G027082P07LogArgument_exact : q11EdgeS001G027082P07U ^ 2 + q11EdgeS001G027082Y ^ 2 = q11EdgeS001G027082P07LogArgument := by
  have hBridge1 : q11EdgeS001G027082P07U = N3.frac (49920934895680090763) (39167387550439075625) := rfl
  have hInt2 : (39167387550439075625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39167387550439075625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1534084247526289892836459724904469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49920934895680090763 : Int) * (49920934895680090763 : Int) * (1534084247526289892836459724904469140625 : Int) = (2492099740858730194430290273215917922169 : Int) * 39167387550439075625 * 39167387550439075625 := rfl
  have hBridge6 : (q11EdgeS001G027082P07U * q11EdgeS001G027082P07U) = N3.frac (2492099740858730194430290273215917922169) (1534084247526289892836459724904469140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P07U ^ 2) = (q11EdgeS001G027082P07U * q11EdgeS001G027082P07U) := pow_two q11EdgeS001G027082P07U
  have hBridge8 : (q11EdgeS001G027082P07U ^ 2) = N3.frac (2492099740858730194430290273215917922169) (1534084247526289892836459724904469140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
  have hInt10 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3927255673667302125661336895755441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7416473577500000 : Int) * (7416473577500000 : Int) * (3927255673667302125661336895755441 : Int) = (55004080325755648506250000000000 : Int) * 62667820080702521 * 62667820080702521 := rfl
  have hBridge14 : (q11EdgeS001G027082Y * q11EdgeS001G027082Y) = N3.frac (55004080325755648506250000000000) (3927255673667302125661336895755441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G027082Y ^ 2) = (q11EdgeS001G027082Y * q11EdgeS001G027082Y) := pow_two q11EdgeS001G027082Y
  have hBridge16 : (q11EdgeS001G027082Y ^ 2) = N3.frac (55004080325755648506250000000000) (3927255673667302125661336895755441) := hBridge15.trans hBridge14
  have hInt17 : (1534084247526289892836459724904469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3927255673667302125661336895755441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1534084247526289892836459724904469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2492099740858730194430290273215917922169 : Int) * 3927255673667302125661336895755441 + (55004080325755648506250000000000 : Int) * 1534084247526289892836459724904469140625) * (1534084247526289892836459724904469140625 : Int) = (2513585709735978494628044179465917922169 : Int) * 1534084247526289892836459724904469140625 * 3927255673667302125661336895755441 := rfl
  have hBridge21 : ((q11EdgeS001G027082P07U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = N3.frac (2513585709735978494628044179465917922169) (1534084247526289892836459724904469140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G027082P07LogArgument = N3.frac (2513585709735978494628044179465917922169) (1534084247526289892836459724904469140625) := rfl
  have hInt23 : (1534084247526289892836459724904469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1534084247526289892836459724904469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2513585709735978494628044179465917922169 : Int) * 1534084247526289892836459724904469140625 = (2513585709735978494628044179465917922169 : Int) * 1534084247526289892836459724904469140625 := rfl
  have hBridge26 : ((q11EdgeS001G027082P07U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = q11EdgeS001G027082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G027082P07AtanArgument_exact : q11EdgeS001G027082P07U / q11EdgeS001G027082Y = q11EdgeS001G027082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G027082P07U = N3.frac (49920934895680090763) (39167387550439075625) := rfl
  have hBridge2 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
  have hInt3 : (39167387550439075625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4635295985937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7416473577500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49920934895680090763 : Int) * 62667820080702521 * (4635295985937500000 : Int) = (49920934895680090763 : Int) * 39167387550439075625 * (7416473577500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G027082P07U / q11EdgeS001G027082Y) = N3.frac (49920934895680090763) (4635295985937500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G027082P07AtanArgument = N3.frac (49920934895680090763) (4635295985937500000) := rfl
  have hInt10 : (4635295985937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4635295985937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49920934895680090763 : Int) * 4635295985937500000 = (49920934895680090763 : Int) * 4635295985937500000 := rfl
  have hBridge13 : (q11EdgeS001G027082P07U / q11EdgeS001G027082Y) = q11EdgeS001G027082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G027082P07LogK : Int := 1
def q11EdgeS001G027082P07LogDown : Rat := ((900770840885 : Rat) / 1099511627776)
def q11EdgeS001G027082P07LogUp : Rat := ((450385420443 : Rat) / 549755813888)
def q11EdgeS001G027082P07LogY : Rat := ((-198740786891 : Rat) / 2000282468661)
theorem q11EdgeS001G027082P07LogK_exact : logRed q11EdgeS001G027082P07LogArgument = q11EdgeS001G027082P07LogK := by
  have hBridge1 : q11EdgeS001G027082P07LogArgument = N3.frac (2513585709735978494628044179465917922169) (1534084247526289892836459724904469140625) := rfl
  have hInt2 : (1534084247526289892836459724904469140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-230065564167890850772827310883060321 : Int) * 2513585709735978494628044179465917922169 + (376960727761364989584814956616706618 : Int) * 1534084247526289892836459724904469140625 = 1 := rfl
  have hBridge4 : q11EdgeS001G027082P07LogArgument.num = (2513585709735978494628044179465917922169 : Int) ∧ q11EdgeS001G027082P07LogArgument.den = (1534084247526289892836459724904469140625 : Nat) := N3.canonical hInt2 (-230065564167890850772827310883060321) (376960727761364989584814956616706618) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2513585709735978494628044179465917922169 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2513585709735978494628044179465917922169 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2513585709735978494628044179465917922169 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1534084247526289892836459724904469140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1534084247526289892836459724904469140625 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1534084247526289892836459724904469140625 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1534084247526289892836459724904469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1534084247526289892836459724904469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2513585709735978494628044179465917922169 : Int) * 1 * (1534084247526289892836459724904469140625 : Int) = (2513585709735978494628044179465917922169 : Int) * 1534084247526289892836459724904469140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G027082P07LogArgument / pow2z (0 : Int)) = N3.frac (2513585709735978494628044179465917922169) (1534084247526289892836459724904469140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1534084247526289892836459724904469140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1534084247526289892836459724904469140624 rfl
  have hInt41 : (4 : Int) * 1534084247526289892836459724904469140625 < (2513585709735978494628044179465917922169 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1404420139102775912538293638779877204006 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G027082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (130 : Int) - 130 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G027082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G027082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2513585709735978494628044179465917922169 : Int) - (Nat.log2 1534084247526289892836459724904469140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G027082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G027082P07LogDown_exact : rdn (q11EdgeS001G027082P07LogArgument / pow2z q11EdgeS001G027082P07LogK) = q11EdgeS001G027082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G027082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G027082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P07LogArgument = N3.frac (2513585709735978494628044179465917922169) (1534084247526289892836459724904469140625) := rfl
  have hInt10 : (1534084247526289892836459724904469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3068168495052579785672919449808938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2513585709735978494628044179465917922169 : Int) * 1 * (3068168495052579785672919449808938281250 : Int) = (2513585709735978494628044179465917922169 : Int) * 1534084247526289892836459724904469140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P07LogArgument / pow2z q11EdgeS001G027082P07LogK) = N3.frac (2513585709735978494628044179465917922169) (3068168495052579785672919449808938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3068168495052579785672919449808938281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (900770840885 : Int) * 3068168495052579785672919449808938281250 ≤ (2513585709735978494628044179465917922169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 920709991462199046544800727419737659894 rfl
  have hInt18 : (2513585709735978494628044179465917922169 : Int) * 1099511627776 < ((900770840885 : Int)+1) * 3068168495052579785672919449808938281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147458503590380739128118722389200621355 rfl
  have hBridge19 : (rdn (q11EdgeS001G027082P07LogArgument / pow2z q11EdgeS001G027082P07LogK)) = N3.frac (900770840885) 1099511627776 := root129_rdn_cert (900770840885 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082P07LogDown = N3.frac (900770840885) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900770840885 : Int) * 1099511627776 = (900770840885 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G027082P07LogArgument / pow2z q11EdgeS001G027082P07LogK)) = q11EdgeS001G027082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082P07LogUp_exact : rup (q11EdgeS001G027082P07LogArgument / pow2z q11EdgeS001G027082P07LogK) = q11EdgeS001G027082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G027082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G027082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P07LogArgument = N3.frac (2513585709735978494628044179465917922169) (1534084247526289892836459724904469140625) := rfl
  have hInt10 : (1534084247526289892836459724904469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3068168495052579785672919449808938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2513585709735978494628044179465917922169 : Int) * 1 * (3068168495052579785672919449808938281250 : Int) = (2513585709735978494628044179465917922169 : Int) * 1534084247526289892836459724904469140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P07LogArgument / pow2z q11EdgeS001G027082P07LogK) = N3.frac (2513585709735978494628044179465917922169) (3068168495052579785672919449808938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3068168495052579785672919449808938281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((900770840886 : Int)-1) * 3068168495052579785672919449808938281250 < (2513585709735978494628044179465917922169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 920709991462199046544800727419737659893 rfl
  have hInt18 : (2513585709735978494628044179465917922169 : Int) * 1099511627776 ≤ (900770840886 : Int) * 3068168495052579785672919449808938281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2147458503590380739128118722389200621356 rfl
  have hBridge19 : (rup (q11EdgeS001G027082P07LogArgument / pow2z q11EdgeS001G027082P07LogK)) = N3.frac (900770840886) 1099511627776 := root129_rup_cert (900770840886 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082P07LogUp = N3.frac (450385420443) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900770840886 : Int) * 549755813888 = (450385420443 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G027082P07LogArgument / pow2z q11EdgeS001G027082P07LogK)) = q11EdgeS001G027082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082P07LogY_exact : logCoordinate q11EdgeS001G027082P07LogDown = q11EdgeS001G027082P07LogY := by
  have hBridge1 : q11EdgeS001G027082P07LogDown = N3.frac (900770840885) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((900770840885 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-198740786891 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G027082P07LogDown - (1 : Rat)) = N3.frac (-198740786891) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((900770840885 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2000282468661 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G027082P07LogDown + (1 : Rat)) = N3.frac (2000282468661) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-198740786891 : Int) * 1099511627776 * (2000282468661 : Int) = (-198740786891 : Int) * 1099511627776 * (2000282468661 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G027082P07LogDown - (1 : Rat)) / (q11EdgeS001G027082P07LogDown + (1 : Rat))) = N3.frac (-198740786891) (2000282468661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G027082P07LogDown = ((q11EdgeS001G027082P07LogDown - (1 : Rat)) / (q11EdgeS001G027082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G027082P07LogDown = N3.frac (-198740786891) (2000282468661) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G027082P07LogY = N3.frac (-198740786891) (2000282468661) := rfl
  have hInt23 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-198740786891 : Int) * 2000282468661 = (-198740786891 : Int) * 2000282468661 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G027082P07LogDown = q11EdgeS001G027082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G027082P07LogH0 : Rat := ((396104010103940121039245838447222318608928675963934703851661059968599586057978580238374599191076433913987759222643595435262252 : Rat) / 394797156236027795962461130973534197647504736663082013972832633623770452349446437371020438869266903088722810359032854946311385)
def q11EdgeS001G027082P07LogH1 : Rat := ((33086666773072215954702650708167405349609806202157850594671275300237305298292235747981491106393473707 : Rat) / 98671415508177224051656955103576402300067397380671868709804323730544657086244972574129555387117801185)
def q11EdgeS001G027082P07LogH2 : Rat := ((4967224463962177734206340917273934593779198595824397687131870510148611187552 : Rat) / 24660887457271100202971423185994475297464750722957709249984390546435401394985)
def q11EdgeS001G027082P07LogH3 : Rat := ((177462458389205959325697152726829497310409482647431 : Rat) / 1232696150243817890700830835226213006322072233402557)
def q11EdgeS001G027082P07LogH4 : Rat := ((4929767844680497090608340 : Rat) / 44012429498757988918462131)
def q11EdgeS001G027082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082P07LogP1 : Rat := ((39497900374053877445881 : Rat) / 4001129954432544447132921)
def q11EdgeS001G027082P07LogP2 : Rat := ((1560084133958685431855629532098162660083866161 : Rat) / 16009040912257375203906893963976792289897041992241)
def q11EdgeS001G027082P07LogP3 : Rat := ((61620047698242280767935987038510168729960176223026047712010524732841 : Rat) / 64054253135769091436289410872712922850557794085604439610349066354377665961)
def q11EdgeS001G027082P07LogP4 : Rat := ((2433862505029621551471518516757330424143636798523183045233703658008873954902530052960877921 : Rat) / 256289390930330452082225857411886759220954278910836022622868373326090018405831097595141702304202081)
def q11EdgeS001G027082P07LogP5 : Rat := ((96132458747805196254341879998818604621824012995645827817389715526317306322495065751112711340792618217998925293401 : Rat) / 1025447159054617651850548392139049864019492822501511724604760087334468707401159577587066074985108839191487819114371051808601)
def q11EdgeS001G027082P07LogP6 : Rat := ((3797030278333653804157105880617924371601408957177348462651695997367556798986905568246653279221541908289933694113505949389585374423931281 : Rat) / 4102947344781184483313676799958923357854170785368055138703024947460504447348389866867821407302749702408575900720633445102112744696214983966098053521)
theorem q11EdgeS001G027082P07LogH6_exact : hsum (q11EdgeS001G027082P07LogY ^ 2) 6 0 = q11EdgeS001G027082P07LogH6 := by
  have hBridge1 : q11EdgeS001G027082P07LogY = N3.frac (-198740786891) (2000282468661) := rfl
  have hInt2 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198740786891 : Int) * (-198740786891 : Int) * (4001129954432544447132921 : Int) = (39497900374053877445881 : Int) * 2000282468661 * 2000282468661 := rfl
  have hBridge6 : (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) = N3.frac (39497900374053877445881) (4001129954432544447132921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P07LogY ^ 2) = (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) := pow_two q11EdgeS001G027082P07LogY
  have hBridge8 : (q11EdgeS001G027082P07LogY ^ 2) = N3.frac (39497900374053877445881) (4001129954432544447132921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G027082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G027082P07LogH5_exact : hsum (q11EdgeS001G027082P07LogY ^ 2) 5 1 = q11EdgeS001G027082P07LogH5 := by
  have hBridge1 : q11EdgeS001G027082P07LogY = N3.frac (-198740786891) (2000282468661) := rfl
  have hInt2 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198740786891 : Int) * (-198740786891 : Int) * (4001129954432544447132921 : Int) = (39497900374053877445881 : Int) * 2000282468661 * 2000282468661 := rfl
  have hBridge6 : (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) = N3.frac (39497900374053877445881) (4001129954432544447132921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P07LogY ^ 2) = (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) := pow_two q11EdgeS001G027082P07LogY
  have hBridge8 : (q11EdgeS001G027082P07LogY ^ 2) = N3.frac (39497900374053877445881) (4001129954432544447132921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39497900374053877445881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4001129954432544447132921 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G027082P07LogY ^ 2) * q11EdgeS001G027082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082P07LogY ^ 2) * q11EdgeS001G027082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082P07LogY ^ 2) * q11EdgeS001G027082P07LogH6)) = q11EdgeS001G027082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P07LogY ^ 2) 5 0 q11EdgeS001G027082P07LogH6 q11EdgeS001G027082P07LogH5 q11EdgeS001G027082P07LogH6_exact hBridge32
theorem q11EdgeS001G027082P07LogH4_exact : hsum (q11EdgeS001G027082P07LogY ^ 2) 4 2 = q11EdgeS001G027082P07LogH4 := by
  have hBridge1 : q11EdgeS001G027082P07LogY = N3.frac (-198740786891) (2000282468661) := rfl
  have hInt2 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198740786891 : Int) * (-198740786891 : Int) * (4001129954432544447132921 : Int) = (39497900374053877445881 : Int) * 2000282468661 * 2000282468661 := rfl
  have hBridge6 : (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) = N3.frac (39497900374053877445881) (4001129954432544447132921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P07LogY ^ 2) = (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) := pow_two q11EdgeS001G027082P07LogY
  have hBridge8 : (q11EdgeS001G027082P07LogY ^ 2) = N3.frac (39497900374053877445881) (4001129954432544447132921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P07LogH4 = N3.frac (4929767844680497090608340) (44012429498757988918462131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44012429498757988918462131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39497900374053877445881 : Int) * (1 : Int) * (44012429498757988918462131 : Int) = (39497900374053877445881 : Int) * 4001129954432544447132921 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G027082P07LogY ^ 2) * q11EdgeS001G027082P07LogH5) = N3.frac (39497900374053877445881) (44012429498757988918462131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44012429498757988918462131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44012429498757988918462131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44012429498757988918462131 + (39497900374053877445881 : Int) * 9) * (44012429498757988918462131 : Int) = (4929767844680497090608340 : Int) * 9 * 44012429498757988918462131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082P07LogY ^ 2) * q11EdgeS001G027082P07LogH5)) = N3.frac (4929767844680497090608340) (44012429498757988918462131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44012429498757988918462131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44012429498757988918462131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4929767844680497090608340 : Int) * 44012429498757988918462131 = (4929767844680497090608340 : Int) * 44012429498757988918462131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082P07LogY ^ 2) * q11EdgeS001G027082P07LogH5)) = q11EdgeS001G027082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P07LogY ^ 2) 4 1 q11EdgeS001G027082P07LogH5 q11EdgeS001G027082P07LogH4 q11EdgeS001G027082P07LogH5_exact hBridge32
theorem q11EdgeS001G027082P07LogH3_exact : hsum (q11EdgeS001G027082P07LogY ^ 2) 3 3 = q11EdgeS001G027082P07LogH3 := by
  have hBridge1 : q11EdgeS001G027082P07LogY = N3.frac (-198740786891) (2000282468661) := rfl
  have hInt2 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198740786891 : Int) * (-198740786891 : Int) * (4001129954432544447132921 : Int) = (39497900374053877445881 : Int) * 2000282468661 * 2000282468661 := rfl
  have hBridge6 : (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) = N3.frac (39497900374053877445881) (4001129954432544447132921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P07LogY ^ 2) = (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) := pow_two q11EdgeS001G027082P07LogY
  have hBridge8 : (q11EdgeS001G027082P07LogY ^ 2) = N3.frac (39497900374053877445881) (4001129954432544447132921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P07LogH3 = N3.frac (177462458389205959325697152726829497310409482647431) (1232696150243817890700830835226213006322072233402557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P07LogH4 = N3.frac (4929767844680497090608340) (44012429498757988918462131) := rfl
  have hInt19 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44012429498757988918462131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176099450034831127242975833603744715188867461914651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39497900374053877445881 : Int) * (4929767844680497090608340 : Int) * (176099450034831127242975833603744715188867461914651 : Int) = (194715479196404583245902731869254588791717247540 : Int) * 4001129954432544447132921 * 44012429498757988918462131 := rfl
  have hBridge23 : ((q11EdgeS001G027082P07LogY ^ 2) * q11EdgeS001G027082P07LogH4) = N3.frac (194715479196404583245902731869254588791717247540) (176099450034831127242975833603744715188867461914651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176099450034831127242975833603744715188867461914651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1232696150243817890700830835226213006322072233402557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176099450034831127242975833603744715188867461914651 + (194715479196404583245902731869254588791717247540 : Int) * 7) * (1232696150243817890700830835226213006322072233402557 : Int) = (177462458389205959325697152726829497310409482647431 : Int) * 7 * 176099450034831127242975833603744715188867461914651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082P07LogY ^ 2) * q11EdgeS001G027082P07LogH4)) = N3.frac (177462458389205959325697152726829497310409482647431) (1232696150243817890700830835226213006322072233402557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1232696150243817890700830835226213006322072233402557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1232696150243817890700830835226213006322072233402557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177462458389205959325697152726829497310409482647431 : Int) * 1232696150243817890700830835226213006322072233402557 = (177462458389205959325697152726829497310409482647431 : Int) * 1232696150243817890700830835226213006322072233402557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082P07LogY ^ 2) * q11EdgeS001G027082P07LogH4)) = q11EdgeS001G027082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P07LogY ^ 2) 3 2 q11EdgeS001G027082P07LogH4 q11EdgeS001G027082P07LogH3 q11EdgeS001G027082P07LogH4_exact hBridge32
theorem q11EdgeS001G027082P07LogH2_exact : hsum (q11EdgeS001G027082P07LogY ^ 2) 2 4 = q11EdgeS001G027082P07LogH2 := by
  have hBridge1 : q11EdgeS001G027082P07LogY = N3.frac (-198740786891) (2000282468661) := rfl
  have hInt2 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198740786891 : Int) * (-198740786891 : Int) * (4001129954432544447132921 : Int) = (39497900374053877445881 : Int) * 2000282468661 * 2000282468661 := rfl
  have hBridge6 : (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) = N3.frac (39497900374053877445881) (4001129954432544447132921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P07LogY ^ 2) = (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) := pow_two q11EdgeS001G027082P07LogY
  have hBridge8 : (q11EdgeS001G027082P07LogY ^ 2) = N3.frac (39497900374053877445881) (4001129954432544447132921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P07LogH2 = N3.frac (4967224463962177734206340917273934593779198595824397687131870510148611187552) (24660887457271100202971423185994475297464750722957709249984390546435401394985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P07LogH3 = N3.frac (177462458389205959325697152726829497310409482647431) (1232696150243817890700830835226213006322072233402557) := rfl
  have hInt19 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1232696150243817890700830835226213006322072233402557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4932177491454220040594284637198895059492950144591541849996878109287080278997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39497900374053877445881 : Int) * (177462458389205959325697152726829497310409482647431 : Int) * (4932177491454220040594284637198895059492950144591541849996878109287080278997 : Int) = (7009394501591538722411256015007906857249690246571167426998480172306181711 : Int) * 4001129954432544447132921 * 1232696150243817890700830835226213006322072233402557 := rfl
  have hBridge23 : ((q11EdgeS001G027082P07LogY ^ 2) * q11EdgeS001G027082P07LogH3) = N3.frac (7009394501591538722411256015007906857249690246571167426998480172306181711) (4932177491454220040594284637198895059492950144591541849996878109287080278997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4932177491454220040594284637198895059492950144591541849996878109287080278997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24660887457271100202971423185994475297464750722957709249984390546435401394985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4932177491454220040594284637198895059492950144591541849996878109287080278997 + (7009394501591538722411256015007906857249690246571167426998480172306181711 : Int) * 5) * (24660887457271100202971423185994475297464750722957709249984390546435401394985 : Int) = (4967224463962177734206340917273934593779198595824397687131870510148611187552 : Int) * 5 * 4932177491454220040594284637198895059492950144591541849996878109287080278997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082P07LogY ^ 2) * q11EdgeS001G027082P07LogH3)) = N3.frac (4967224463962177734206340917273934593779198595824397687131870510148611187552) (24660887457271100202971423185994475297464750722957709249984390546435401394985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24660887457271100202971423185994475297464750722957709249984390546435401394985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24660887457271100202971423185994475297464750722957709249984390546435401394985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4967224463962177734206340917273934593779198595824397687131870510148611187552 : Int) * 24660887457271100202971423185994475297464750722957709249984390546435401394985 = (4967224463962177734206340917273934593779198595824397687131870510148611187552 : Int) * 24660887457271100202971423185994475297464750722957709249984390546435401394985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082P07LogY ^ 2) * q11EdgeS001G027082P07LogH3)) = q11EdgeS001G027082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P07LogY ^ 2) 2 3 q11EdgeS001G027082P07LogH3 q11EdgeS001G027082P07LogH2 q11EdgeS001G027082P07LogH3_exact hBridge32
theorem q11EdgeS001G027082P07LogH1_exact : hsum (q11EdgeS001G027082P07LogY ^ 2) 1 5 = q11EdgeS001G027082P07LogH1 := by
  have hBridge1 : q11EdgeS001G027082P07LogY = N3.frac (-198740786891) (2000282468661) := rfl
  have hInt2 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198740786891 : Int) * (-198740786891 : Int) * (4001129954432544447132921 : Int) = (39497900374053877445881 : Int) * 2000282468661 * 2000282468661 := rfl
  have hBridge6 : (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) = N3.frac (39497900374053877445881) (4001129954432544447132921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P07LogY ^ 2) = (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) := pow_two q11EdgeS001G027082P07LogY
  have hBridge8 : (q11EdgeS001G027082P07LogY ^ 2) = N3.frac (39497900374053877445881) (4001129954432544447132921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P07LogH1 = N3.frac (33086666773072215954702650708167405349609806202157850594671275300237305298292235747981491106393473707) (98671415508177224051656955103576402300067397380671868709804323730544657086244972574129555387117801185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P07LogH2 = N3.frac (4967224463962177734206340917273934593779198595824397687131870510148611187552) (24660887457271100202971423185994475297464750722957709249984390546435401394985) := rfl
  have hInt19 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24660887457271100202971423185994475297464750722957709249984390546435401394985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98671415508177224051656955103576402300067397380671868709804323730544657086244972574129555387117801185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39497900374053877445881 : Int) * (4967224463962177734206340917273934593779198595824397687131870510148611187552 : Int) * (98671415508177224051656955103576402300067397380671868709804323730544657086244972574129555387117801185 : Int) = (196194937013141270816999006975271249587340408600561024736500723389086269543911556604972644020873312 : Int) * 4001129954432544447132921 * 24660887457271100202971423185994475297464750722957709249984390546435401394985 := rfl
  have hBridge23 : ((q11EdgeS001G027082P07LogY ^ 2) * q11EdgeS001G027082P07LogH2) = N3.frac (196194937013141270816999006975271249587340408600561024736500723389086269543911556604972644020873312) (98671415508177224051656955103576402300067397380671868709804323730544657086244972574129555387117801185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98671415508177224051656955103576402300067397380671868709804323730544657086244972574129555387117801185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98671415508177224051656955103576402300067397380671868709804323730544657086244972574129555387117801185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 98671415508177224051656955103576402300067397380671868709804323730544657086244972574129555387117801185 + (196194937013141270816999006975271249587340408600561024736500723389086269543911556604972644020873312 : Int) * 3) * (98671415508177224051656955103576402300067397380671868709804323730544657086244972574129555387117801185 : Int) = (33086666773072215954702650708167405349609806202157850594671275300237305298292235747981491106393473707 : Int) * 3 * 98671415508177224051656955103576402300067397380671868709804323730544657086244972574129555387117801185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082P07LogY ^ 2) * q11EdgeS001G027082P07LogH2)) = N3.frac (33086666773072215954702650708167405349609806202157850594671275300237305298292235747981491106393473707) (98671415508177224051656955103576402300067397380671868709804323730544657086244972574129555387117801185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98671415508177224051656955103576402300067397380671868709804323730544657086244972574129555387117801185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98671415508177224051656955103576402300067397380671868709804323730544657086244972574129555387117801185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33086666773072215954702650708167405349609806202157850594671275300237305298292235747981491106393473707 : Int) * 98671415508177224051656955103576402300067397380671868709804323730544657086244972574129555387117801185 = (33086666773072215954702650708167405349609806202157850594671275300237305298292235747981491106393473707 : Int) * 98671415508177224051656955103576402300067397380671868709804323730544657086244972574129555387117801185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082P07LogY ^ 2) * q11EdgeS001G027082P07LogH2)) = q11EdgeS001G027082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P07LogY ^ 2) 1 4 q11EdgeS001G027082P07LogH2 q11EdgeS001G027082P07LogH1 q11EdgeS001G027082P07LogH2_exact hBridge32
theorem q11EdgeS001G027082P07LogH0_exact : hsum (q11EdgeS001G027082P07LogY ^ 2) 0 6 = q11EdgeS001G027082P07LogH0 := by
  have hBridge1 : q11EdgeS001G027082P07LogY = N3.frac (-198740786891) (2000282468661) := rfl
  have hInt2 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198740786891 : Int) * (-198740786891 : Int) * (4001129954432544447132921 : Int) = (39497900374053877445881 : Int) * 2000282468661 * 2000282468661 := rfl
  have hBridge6 : (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) = N3.frac (39497900374053877445881) (4001129954432544447132921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P07LogY ^ 2) = (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) := pow_two q11EdgeS001G027082P07LogY
  have hBridge8 : (q11EdgeS001G027082P07LogY ^ 2) = N3.frac (39497900374053877445881) (4001129954432544447132921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P07LogH0 = N3.frac (396104010103940121039245838447222318608928675963934703851661059968599586057978580238374599191076433913987759222643595435262252) (394797156236027795962461130973534197647504736663082013972832633623770452349446437371020438869266903088722810359032854946311385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P07LogH1 = N3.frac (33086666773072215954702650708167405349609806202157850594671275300237305298292235747981491106393473707) (98671415508177224051656955103576402300067397380671868709804323730544657086244972574129555387117801185) := rfl
  have hInt19 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98671415508177224051656955103576402300067397380671868709804323730544657086244972574129555387117801185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (394797156236027795962461130973534197647504736663082013972832633623770452349446437371020438869266903088722810359032854946311385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39497900374053877445881 : Int) * (33086666773072215954702650708167405349609806202157850594671275300237305298292235747981491106393473707 : Int) * (394797156236027795962461130973534197647504736663082013972832633623770452349446437371020438869266903088722810359032854946311385 : Int) = (1306853867912325076784707473688120961423939300852689878828426344829133708532142867354160321809530825264948863610740488950867 : Int) * 4001129954432544447132921 * 98671415508177224051656955103576402300067397380671868709804323730544657086244972574129555387117801185 := rfl
  have hBridge23 : ((q11EdgeS001G027082P07LogY ^ 2) * q11EdgeS001G027082P07LogH1) = N3.frac (1306853867912325076784707473688120961423939300852689878828426344829133708532142867354160321809530825264948863610740488950867) (394797156236027795962461130973534197647504736663082013972832633623770452349446437371020438869266903088722810359032854946311385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (394797156236027795962461130973534197647504736663082013972832633623770452349446437371020438869266903088722810359032854946311385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (394797156236027795962461130973534197647504736663082013972832633623770452349446437371020438869266903088722810359032854946311385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 394797156236027795962461130973534197647504736663082013972832633623770452349446437371020438869266903088722810359032854946311385 + (1306853867912325076784707473688120961423939300852689878828426344829133708532142867354160321809530825264948863610740488950867 : Int) * 1) * (394797156236027795962461130973534197647504736663082013972832633623770452349446437371020438869266903088722810359032854946311385 : Int) = (396104010103940121039245838447222318608928675963934703851661059968599586057978580238374599191076433913987759222643595435262252 : Int) * 1 * 394797156236027795962461130973534197647504736663082013972832633623770452349446437371020438869266903088722810359032854946311385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082P07LogY ^ 2) * q11EdgeS001G027082P07LogH1)) = N3.frac (396104010103940121039245838447222318608928675963934703851661059968599586057978580238374599191076433913987759222643595435262252) (394797156236027795962461130973534197647504736663082013972832633623770452349446437371020438869266903088722810359032854946311385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (394797156236027795962461130973534197647504736663082013972832633623770452349446437371020438869266903088722810359032854946311385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (394797156236027795962461130973534197647504736663082013972832633623770452349446437371020438869266903088722810359032854946311385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (396104010103940121039245838447222318608928675963934703851661059968599586057978580238374599191076433913987759222643595435262252 : Int) * 394797156236027795962461130973534197647504736663082013972832633623770452349446437371020438869266903088722810359032854946311385 = (396104010103940121039245838447222318608928675963934703851661059968599586057978580238374599191076433913987759222643595435262252 : Int) * 394797156236027795962461130973534197647504736663082013972832633623770452349446437371020438869266903088722810359032854946311385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082P07LogY ^ 2) * q11EdgeS001G027082P07LogH1)) = q11EdgeS001G027082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P07LogY ^ 2) 0 5 q11EdgeS001G027082P07LogH1 q11EdgeS001G027082P07LogH0 q11EdgeS001G027082P07LogH1_exact hBridge32
theorem q11EdgeS001G027082P07LogP0_exact : (q11EdgeS001G027082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G027082P07LogP0 := by
  have hBridge1 : q11EdgeS001G027082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G027082P07LogP1_exact : (q11EdgeS001G027082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G027082P07LogP1 := by
  have hBridge1 : q11EdgeS001G027082P07LogP1 = N3.frac (39497900374053877445881) (4001129954432544447132921) := rfl
  have hBridge2 : q11EdgeS001G027082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082P07LogY = N3.frac (-198740786891) (2000282468661) := rfl
  have hInt4 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198740786891 : Int) * (-198740786891 : Int) * (4001129954432544447132921 : Int) = (39497900374053877445881 : Int) * 2000282468661 * 2000282468661 := rfl
  have hBridge8 : (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) = N3.frac (39497900374053877445881) (4001129954432544447132921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P07LogY ^ 2) = (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) := pow_two q11EdgeS001G027082P07LogY
  have hBridge10 : (q11EdgeS001G027082P07LogY ^ 2) = N3.frac (39497900374053877445881) (4001129954432544447132921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (39497900374053877445881 : Int) * (4001129954432544447132921 : Int) = (39497900374053877445881 : Int) * 1 * 4001129954432544447132921 := rfl
  have hBridge15 : (q11EdgeS001G027082P07LogP0 * (q11EdgeS001G027082P07LogY ^ 2)) = N3.frac (39497900374053877445881) (4001129954432544447132921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39497900374053877445881 : Int) * 4001129954432544447132921 = (39497900374053877445881 : Int) * 4001129954432544447132921 := rfl
  have hBridge19 : (q11EdgeS001G027082P07LogP0 * (q11EdgeS001G027082P07LogY ^ 2)) = q11EdgeS001G027082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P07LogY ^ 2) 0 q11EdgeS001G027082P07LogP0 q11EdgeS001G027082P07LogP1 q11EdgeS001G027082P07LogP0_exact hBridge19
theorem q11EdgeS001G027082P07LogP2_exact : (q11EdgeS001G027082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G027082P07LogP2 := by
  have hBridge1 : q11EdgeS001G027082P07LogP2 = N3.frac (1560084133958685431855629532098162660083866161) (16009040912257375203906893963976792289897041992241) := rfl
  have hBridge2 : q11EdgeS001G027082P07LogP1 = N3.frac (39497900374053877445881) (4001129954432544447132921) := rfl
  have hBridge3 : q11EdgeS001G027082P07LogY = N3.frac (-198740786891) (2000282468661) := rfl
  have hInt4 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198740786891 : Int) * (-198740786891 : Int) * (4001129954432544447132921 : Int) = (39497900374053877445881 : Int) * 2000282468661 * 2000282468661 := rfl
  have hBridge8 : (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) = N3.frac (39497900374053877445881) (4001129954432544447132921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P07LogY ^ 2) = (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) := pow_two q11EdgeS001G027082P07LogY
  have hBridge10 : (q11EdgeS001G027082P07LogY ^ 2) = N3.frac (39497900374053877445881) (4001129954432544447132921) := hBridge9.trans hBridge8
  have hInt11 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16009040912257375203906893963976792289897041992241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39497900374053877445881 : Int) * (39497900374053877445881 : Int) * (16009040912257375203906893963976792289897041992241 : Int) = (1560084133958685431855629532098162660083866161 : Int) * 4001129954432544447132921 * 4001129954432544447132921 := rfl
  have hBridge15 : (q11EdgeS001G027082P07LogP1 * (q11EdgeS001G027082P07LogY ^ 2)) = N3.frac (1560084133958685431855629532098162660083866161) (16009040912257375203906893963976792289897041992241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16009040912257375203906893963976792289897041992241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16009040912257375203906893963976792289897041992241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1560084133958685431855629532098162660083866161 : Int) * 16009040912257375203906893963976792289897041992241 = (1560084133958685431855629532098162660083866161 : Int) * 16009040912257375203906893963976792289897041992241 := rfl
  have hBridge19 : (q11EdgeS001G027082P07LogP1 * (q11EdgeS001G027082P07LogY ^ 2)) = q11EdgeS001G027082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P07LogY ^ 2) 1 q11EdgeS001G027082P07LogP1 q11EdgeS001G027082P07LogP2 q11EdgeS001G027082P07LogP1_exact hBridge19
theorem q11EdgeS001G027082P07LogP3_exact : (q11EdgeS001G027082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G027082P07LogP3 := by
  have hBridge1 : q11EdgeS001G027082P07LogP3 = N3.frac (61620047698242280767935987038510168729960176223026047712010524732841) (64054253135769091436289410872712922850557794085604439610349066354377665961) := rfl
  have hBridge2 : q11EdgeS001G027082P07LogP2 = N3.frac (1560084133958685431855629532098162660083866161) (16009040912257375203906893963976792289897041992241) := rfl
  have hBridge3 : q11EdgeS001G027082P07LogY = N3.frac (-198740786891) (2000282468661) := rfl
  have hInt4 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198740786891 : Int) * (-198740786891 : Int) * (4001129954432544447132921 : Int) = (39497900374053877445881 : Int) * 2000282468661 * 2000282468661 := rfl
  have hBridge8 : (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) = N3.frac (39497900374053877445881) (4001129954432544447132921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P07LogY ^ 2) = (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) := pow_two q11EdgeS001G027082P07LogY
  have hBridge10 : (q11EdgeS001G027082P07LogY ^ 2) = N3.frac (39497900374053877445881) (4001129954432544447132921) := hBridge9.trans hBridge8
  have hInt11 : (16009040912257375203906893963976792289897041992241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64054253135769091436289410872712922850557794085604439610349066354377665961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1560084133958685431855629532098162660083866161 : Int) * (39497900374053877445881 : Int) * (64054253135769091436289410872712922850557794085604439610349066354377665961 : Int) = (61620047698242280767935987038510168729960176223026047712010524732841 : Int) * 16009040912257375203906893963976792289897041992241 * 4001129954432544447132921 := rfl
  have hBridge15 : (q11EdgeS001G027082P07LogP2 * (q11EdgeS001G027082P07LogY ^ 2)) = N3.frac (61620047698242280767935987038510168729960176223026047712010524732841) (64054253135769091436289410872712922850557794085604439610349066354377665961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64054253135769091436289410872712922850557794085604439610349066354377665961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64054253135769091436289410872712922850557794085604439610349066354377665961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61620047698242280767935987038510168729960176223026047712010524732841 : Int) * 64054253135769091436289410872712922850557794085604439610349066354377665961 = (61620047698242280767935987038510168729960176223026047712010524732841 : Int) * 64054253135769091436289410872712922850557794085604439610349066354377665961 := rfl
  have hBridge19 : (q11EdgeS001G027082P07LogP2 * (q11EdgeS001G027082P07LogY ^ 2)) = q11EdgeS001G027082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P07LogY ^ 2) 2 q11EdgeS001G027082P07LogP2 q11EdgeS001G027082P07LogP3 q11EdgeS001G027082P07LogP2_exact hBridge19
theorem q11EdgeS001G027082P07LogP4_exact : (q11EdgeS001G027082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G027082P07LogP4 := by
  have hBridge1 : q11EdgeS001G027082P07LogP4 = N3.frac (2433862505029621551471518516757330424143636798523183045233703658008873954902530052960877921) (256289390930330452082225857411886759220954278910836022622868373326090018405831097595141702304202081) := rfl
  have hBridge2 : q11EdgeS001G027082P07LogP3 = N3.frac (61620047698242280767935987038510168729960176223026047712010524732841) (64054253135769091436289410872712922850557794085604439610349066354377665961) := rfl
  have hBridge3 : q11EdgeS001G027082P07LogY = N3.frac (-198740786891) (2000282468661) := rfl
  have hInt4 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198740786891 : Int) * (-198740786891 : Int) * (4001129954432544447132921 : Int) = (39497900374053877445881 : Int) * 2000282468661 * 2000282468661 := rfl
  have hBridge8 : (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) = N3.frac (39497900374053877445881) (4001129954432544447132921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P07LogY ^ 2) = (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) := pow_two q11EdgeS001G027082P07LogY
  have hBridge10 : (q11EdgeS001G027082P07LogY ^ 2) = N3.frac (39497900374053877445881) (4001129954432544447132921) := hBridge9.trans hBridge8
  have hInt11 : (64054253135769091436289410872712922850557794085604439610349066354377665961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (256289390930330452082225857411886759220954278910836022622868373326090018405831097595141702304202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61620047698242280767935987038510168729960176223026047712010524732841 : Int) * (39497900374053877445881 : Int) * (256289390930330452082225857411886759220954278910836022622868373326090018405831097595141702304202081 : Int) = (2433862505029621551471518516757330424143636798523183045233703658008873954902530052960877921 : Int) * 64054253135769091436289410872712922850557794085604439610349066354377665961 * 4001129954432544447132921 := rfl
  have hBridge15 : (q11EdgeS001G027082P07LogP3 * (q11EdgeS001G027082P07LogY ^ 2)) = N3.frac (2433862505029621551471518516757330424143636798523183045233703658008873954902530052960877921) (256289390930330452082225857411886759220954278910836022622868373326090018405831097595141702304202081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (256289390930330452082225857411886759220954278910836022622868373326090018405831097595141702304202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (256289390930330452082225857411886759220954278910836022622868373326090018405831097595141702304202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2433862505029621551471518516757330424143636798523183045233703658008873954902530052960877921 : Int) * 256289390930330452082225857411886759220954278910836022622868373326090018405831097595141702304202081 = (2433862505029621551471518516757330424143636798523183045233703658008873954902530052960877921 : Int) * 256289390930330452082225857411886759220954278910836022622868373326090018405831097595141702304202081 := rfl
  have hBridge19 : (q11EdgeS001G027082P07LogP3 * (q11EdgeS001G027082P07LogY ^ 2)) = q11EdgeS001G027082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P07LogY ^ 2) 3 q11EdgeS001G027082P07LogP3 q11EdgeS001G027082P07LogP4 q11EdgeS001G027082P07LogP3_exact hBridge19
theorem q11EdgeS001G027082P07LogP5_exact : (q11EdgeS001G027082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G027082P07LogP5 := by
  have hBridge1 : q11EdgeS001G027082P07LogP5 = N3.frac (96132458747805196254341879998818604621824012995645827817389715526317306322495065751112711340792618217998925293401) (1025447159054617651850548392139049864019492822501511724604760087334468707401159577587066074985108839191487819114371051808601) := rfl
  have hBridge2 : q11EdgeS001G027082P07LogP4 = N3.frac (2433862505029621551471518516757330424143636798523183045233703658008873954902530052960877921) (256289390930330452082225857411886759220954278910836022622868373326090018405831097595141702304202081) := rfl
  have hBridge3 : q11EdgeS001G027082P07LogY = N3.frac (-198740786891) (2000282468661) := rfl
  have hInt4 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198740786891 : Int) * (-198740786891 : Int) * (4001129954432544447132921 : Int) = (39497900374053877445881 : Int) * 2000282468661 * 2000282468661 := rfl
  have hBridge8 : (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) = N3.frac (39497900374053877445881) (4001129954432544447132921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P07LogY ^ 2) = (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) := pow_two q11EdgeS001G027082P07LogY
  have hBridge10 : (q11EdgeS001G027082P07LogY ^ 2) = N3.frac (39497900374053877445881) (4001129954432544447132921) := hBridge9.trans hBridge8
  have hInt11 : (256289390930330452082225857411886759220954278910836022622868373326090018405831097595141702304202081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1025447159054617651850548392139049864019492822501511724604760087334468707401159577587066074985108839191487819114371051808601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2433862505029621551471518516757330424143636798523183045233703658008873954902530052960877921 : Int) * (39497900374053877445881 : Int) * (1025447159054617651850548392139049864019492822501511724604760087334468707401159577587066074985108839191487819114371051808601 : Int) = (96132458747805196254341879998818604621824012995645827817389715526317306322495065751112711340792618217998925293401 : Int) * 256289390930330452082225857411886759220954278910836022622868373326090018405831097595141702304202081 * 4001129954432544447132921 := rfl
  have hBridge15 : (q11EdgeS001G027082P07LogP4 * (q11EdgeS001G027082P07LogY ^ 2)) = N3.frac (96132458747805196254341879998818604621824012995645827817389715526317306322495065751112711340792618217998925293401) (1025447159054617651850548392139049864019492822501511724604760087334468707401159577587066074985108839191487819114371051808601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1025447159054617651850548392139049864019492822501511724604760087334468707401159577587066074985108839191487819114371051808601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1025447159054617651850548392139049864019492822501511724604760087334468707401159577587066074985108839191487819114371051808601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96132458747805196254341879998818604621824012995645827817389715526317306322495065751112711340792618217998925293401 : Int) * 1025447159054617651850548392139049864019492822501511724604760087334468707401159577587066074985108839191487819114371051808601 = (96132458747805196254341879998818604621824012995645827817389715526317306322495065751112711340792618217998925293401 : Int) * 1025447159054617651850548392139049864019492822501511724604760087334468707401159577587066074985108839191487819114371051808601 := rfl
  have hBridge19 : (q11EdgeS001G027082P07LogP4 * (q11EdgeS001G027082P07LogY ^ 2)) = q11EdgeS001G027082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P07LogY ^ 2) 4 q11EdgeS001G027082P07LogP4 q11EdgeS001G027082P07LogP5 q11EdgeS001G027082P07LogP4_exact hBridge19
theorem q11EdgeS001G027082P07LogP6_exact : (q11EdgeS001G027082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G027082P07LogP6 := by
  have hBridge1 : q11EdgeS001G027082P07LogP6 = N3.frac (3797030278333653804157105880617924371601408957177348462651695997367556798986905568246653279221541908289933694113505949389585374423931281) (4102947344781184483313676799958923357854170785368055138703024947460504447348389866867821407302749702408575900720633445102112744696214983966098053521) := rfl
  have hBridge2 : q11EdgeS001G027082P07LogP5 = N3.frac (96132458747805196254341879998818604621824012995645827817389715526317306322495065751112711340792618217998925293401) (1025447159054617651850548392139049864019492822501511724604760087334468707401159577587066074985108839191487819114371051808601) := rfl
  have hBridge3 : q11EdgeS001G027082P07LogY = N3.frac (-198740786891) (2000282468661) := rfl
  have hInt4 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198740786891 : Int) * (-198740786891 : Int) * (4001129954432544447132921 : Int) = (39497900374053877445881 : Int) * 2000282468661 * 2000282468661 := rfl
  have hBridge8 : (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) = N3.frac (39497900374053877445881) (4001129954432544447132921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P07LogY ^ 2) = (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) := pow_two q11EdgeS001G027082P07LogY
  have hBridge10 : (q11EdgeS001G027082P07LogY ^ 2) = N3.frac (39497900374053877445881) (4001129954432544447132921) := hBridge9.trans hBridge8
  have hInt11 : (1025447159054617651850548392139049864019492822501511724604760087334468707401159577587066074985108839191487819114371051808601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4102947344781184483313676799958923357854170785368055138703024947460504447348389866867821407302749702408575900720633445102112744696214983966098053521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96132458747805196254341879998818604621824012995645827817389715526317306322495065751112711340792618217998925293401 : Int) * (39497900374053877445881 : Int) * (4102947344781184483313676799958923357854170785368055138703024947460504447348389866867821407302749702408575900720633445102112744696214983966098053521 : Int) = (3797030278333653804157105880617924371601408957177348462651695997367556798986905568246653279221541908289933694113505949389585374423931281 : Int) * 1025447159054617651850548392139049864019492822501511724604760087334468707401159577587066074985108839191487819114371051808601 * 4001129954432544447132921 := rfl
  have hBridge15 : (q11EdgeS001G027082P07LogP5 * (q11EdgeS001G027082P07LogY ^ 2)) = N3.frac (3797030278333653804157105880617924371601408957177348462651695997367556798986905568246653279221541908289933694113505949389585374423931281) (4102947344781184483313676799958923357854170785368055138703024947460504447348389866867821407302749702408575900720633445102112744696214983966098053521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4102947344781184483313676799958923357854170785368055138703024947460504447348389866867821407302749702408575900720633445102112744696214983966098053521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4102947344781184483313676799958923357854170785368055138703024947460504447348389866867821407302749702408575900720633445102112744696214983966098053521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3797030278333653804157105880617924371601408957177348462651695997367556798986905568246653279221541908289933694113505949389585374423931281 : Int) * 4102947344781184483313676799958923357854170785368055138703024947460504447348389866867821407302749702408575900720633445102112744696214983966098053521 = (3797030278333653804157105880617924371601408957177348462651695997367556798986905568246653279221541908289933694113505949389585374423931281 : Int) * 4102947344781184483313676799958923357854170785368055138703024947460504447348389866867821407302749702408575900720633445102112744696214983966098053521 := rfl
  have hBridge19 : (q11EdgeS001G027082P07LogP5 * (q11EdgeS001G027082P07LogY ^ 2)) = q11EdgeS001G027082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P07LogY ^ 2) 5 q11EdgeS001G027082P07LogP5 q11EdgeS001G027082P07LogP6 q11EdgeS001G027082P07LogP5_exact hBridge19
def q11EdgeS001G027082P07LogPositive : QI := ⟨((542913203083 : Rat) / 1099511627776), ((542913203085 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G027082P07LogPositive_exact : logPos q11EdgeS001G027082P07LogArgument q11EdgeS001G027082P07LogK = q11EdgeS001G027082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G027082P07LogArgument q11EdgeS001G027082P07LogK q11EdgeS001G027082P07LogDown q11EdgeS001G027082P07LogUp q11EdgeS001G027082P07LogY q11EdgeS001G027082P07LogH0 q11EdgeS001G027082P07LogP6 q11EdgeS001G027082P07LogPositive
    q11EdgeS001G027082P07LogDown_exact q11EdgeS001G027082P07LogUp_exact q11EdgeS001G027082P07LogY_exact q11EdgeS001G027082P07LogH0_exact q11EdgeS001G027082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P07LogDown = N3.frac (900770840885) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G027082P07LogUp = N3.frac (450385420443) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G027082P07LogY = N3.frac (-198740786891) (2000282468661) := rfl
  have hBridge7 : q11EdgeS001G027082P07LogH0 = N3.frac (396104010103940121039245838447222318608928675963934703851661059968599586057978580238374599191076433913987759222643595435262252) (394797156236027795962461130973534197647504736663082013972832633623770452349446437371020438869266903088722810359032854946311385) := rfl
  have hBridge8 : q11EdgeS001G027082P07LogP6 = N3.frac (3797030278333653804157105880617924371601408957177348462651695997367556798986905568246653279221541908289933694113505949389585374423931281) (4102947344781184483313676799958923357854170785368055138703024947460504447348389866867821407302749702408575900720633445102112744696214983966098053521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (900770840885 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 900770840884 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G027082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2000282468661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2000282468660 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-198740786891 : Int) * 1 < (0 : Int) * 2000282468661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198740786890 rfl
  have hBridge16 : q11EdgeS001G027082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G027082P07LogY) = N3.frac (198740786891) (2000282468661) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-198740786891) (2000282468661))
  have hInt18 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (394797156236027795962461130973534197647504736663082013972832633623770452349446437371020438869266903088722810359032854946311385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (789705830296144190496406559548999035126256673339120406330285356571937714716339387181296290242104840353612709014507982832414461803810005485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-198740786891 : Int) * (396104010103940121039245838447222318608928675963934703851661059968599586057978580238374599191076433913987759222643595435262252 : Int) * (789705830296144190496406559548999035126256673339120406330285356571937714716339387181296290242104840353612709014507982832414461803810005485 : Int) = (-78722022658737674354885502626198025173555997559567140980022167595582621484459535785397550198061262541392086279650030622045475611428738532 : Int) * 2000282468661 * 394797156236027795962461130973534197647504736663082013972832633623770452349446437371020438869266903088722810359032854946311385 := rfl
  have hBridge22 : (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogH0) = N3.frac (-78722022658737674354885502626198025173555997559567140980022167595582621484459535785397550198061262541392086279650030622045475611428738532) (789705830296144190496406559548999035126256673339120406330285356571937714716339387181296290242104840353612709014507982832414461803810005485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (789705830296144190496406559548999035126256673339120406330285356571937714716339387181296290242104840353612709014507982832414461803810005485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (789705830296144190496406559548999035126256673339120406330285356571937714716339387181296290242104840353612709014507982832414461803810005485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-78722022658737674354885502626198025173555997559567140980022167595582621484459535785397550198061262541392086279650030622045475611428738532 : Int) * (789705830296144190496406559548999035126256673339120406330285356571937714716339387181296290242104840353612709014507982832414461803810005485 : Int) = (-157444045317475348709771005252396050347111995119134281960044335191165242968919071570795100396122525082784172559300061244090951222857477064 : Int) * 1 * 789705830296144190496406559548999035126256673339120406330285356571937714716339387181296290242104840353612709014507982832414461803810005485 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogH0)) = N3.frac (-157444045317475348709771005252396050347111995119134281960044335191165242968919071570795100396122525082784172559300061244090951222857477064) (789705830296144190496406559548999035126256673339120406330285356571937714716339387181296290242104840353612709014507982832414461803810005485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4102947344781184483313676799958923357854170785368055138703024947460504447348389866867821407302749702408575900720633445102112744696214983966098053521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8207053643605002813146349191046517877644236262191118510333253507654567658738406778421842936382407348147209300350860316468535300187695342630485147228572783205381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (198740786891 : Int) * (3797030278333653804157105880617924371601408957177348462651695997367556798986905568246653279221541908289933694113505949389585374423931281 : Int) * (8207053643605002813146349191046517877644236262191118510333253507654567658738406778421842936382407348147209300350860316468535300187695342630485147228572783205381 : Int) = (754624785364983105285358829703209794931190709953721955708307186972543302784794724238449375889734778771875178542332667052496218433236968607649637371 : Int) * 2000282468661 * 4102947344781184483313676799958923357854170785368055138703024947460504447348389866867821407302749702408575900720633445102112744696214983966098053521 := rfl
  have hBridge32 : ((-q11EdgeS001G027082P07LogY) * q11EdgeS001G027082P07LogP6) = N3.frac (754624785364983105285358829703209794931190709953721955708307186972543302784794724238449375889734778771875178542332667052496218433236968607649637371) (8207053643605002813146349191046517877644236262191118510333253507654567658738406778421842936382407348147209300350860316468535300187695342630485147228572783205381) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2000282468661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-198740786891 : Int) * (-198740786891 : Int) * (4001129954432544447132921 : Int) = (39497900374053877445881 : Int) * 2000282468661 * 2000282468661 := rfl
  have hBridge37 : (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) = N3.frac (39497900374053877445881) (4001129954432544447132921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G027082P07LogY ^ 2) = (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogY) := pow_two q11EdgeS001G027082P07LogY
  have hBridge39 : (q11EdgeS001G027082P07LogY ^ 2) = N3.frac (39497900374053877445881) (4001129954432544447132921) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4001129954432544447132921 - (39497900374053877445881 : Int) * 1) * (4001129954432544447132921 : Int) = (3961632054058490569687040 : Int) * 1 * 4001129954432544447132921 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G027082P07LogY ^ 2)) = N3.frac (3961632054058490569687040) (4001129954432544447132921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8207053643605002813146349191046517877644236262191118510333253507654567658738406778421842936382407348147209300350860316468535300187695342630485147228572783205381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4001129954432544447132921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8126036183319686965131544945402640202424038633114796495169762719321784114065395874144526089783036609652759651562395464675872516538623623623915484717923109437440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3961632054058490569687040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (754624785364983105285358829703209794931190709953721955708307186972543302784794724238449375889734778771875178542332667052496218433236968607649637371 : Int) * 4001129954432544447132921 * (8126036183319686965131544945402640202424038633114796495169762719321784114065395874144526089783036609652759651562395464675872516538623623623915484717923109437440 : Int) = (754624785364983105285358829703209794931190709953721955708307186972543302784794724238449375889734778771875178542332667052496218433236968607649637371 : Int) * 8207053643605002813146349191046517877644236262191118510333253507654567658738406778421842936382407348147209300350860316468535300187695342630485147228572783205381 * (3961632054058490569687040 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G027082P07LogY) * q11EdgeS001G027082P07LogP6) / ((1 : Rat) - (q11EdgeS001G027082P07LogY ^ 2))) = N3.frac (754624785364983105285358829703209794931190709953721955708307186972543302784794724238449375889734778771875178542332667052496218433236968607649637371) (8126036183319686965131544945402640202424038633114796495169762719321784114065395874144526089783036609652759651562395464675872516538623623623915484717923109437440) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8126036183319686965131544945402640202424038633114796495169762719321784114065395874144526089783036609652759651562395464675872516538623623623915484717923109437440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4063018091659843482565772472701320101212019316557398247584881359660892057032697937072263044891518304826379825781197732337936258269311811811957742358961554718720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (754624785364983105285358829703209794931190709953721955708307186972543302784794724238449375889734778771875178542332667052496218433236968607649637371 : Int) * (4063018091659843482565772472701320101212019316557398247584881359660892057032697937072263044891518304826379825781197732337936258269311811811957742358961554718720 : Int) = (754624785364983105285358829703209794931190709953721955708307186972543302784794724238449375889734778771875178542332667052496218433236968607649637371 : Int) * 1 * 8126036183319686965131544945402640202424038633114796495169762719321784114065395874144526089783036609652759651562395464675872516538623623623915484717923109437440 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G027082P07LogY) * q11EdgeS001G027082P07LogP6) / ((1 : Rat) - (q11EdgeS001G027082P07LogY ^ 2)))) = N3.frac (754624785364983105285358829703209794931190709953721955708307186972543302784794724238449375889734778771875178542332667052496218433236968607649637371) (4063018091659843482565772472701320101212019316557398247584881359660892057032697937072263044891518304826379825781197732337936258269311811811957742358961554718720) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G027082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G027082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G027082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G027082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((450385420443 : Int) * 1099511627776 - (900770840885 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G027082P07LogUp - q11EdgeS001G027082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (900770840885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (900770840885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (900770840885 : Int) = (1 : Int) * 1099511627776 * (900770840885 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G027082P07LogUp - q11EdgeS001G027082P07LogDown) / q11EdgeS001G027082P07LogDown) = N3.frac (1) (900770840885) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (789705830296144190496406559548999035126256673339120406330285356571937714716339387181296290242104840353612709014507982832414461803810005485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4063018091659843482565772472701320101212019316557398247584881359660892057032697937072263044891518304826379825781197732337936258269311811811957742358961554718720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (312852393057807948157564480398001647793325487374919665064035864693888688391517741154564254456646909471631246585152225390021091886737009509520746161640039713341440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-157444045317475348709771005252396050347111995119134281960044335191165242968919071570795100396122525082784172559300061244090951222857477064 : Int) * 4063018091659843482565772472701320101212019316557398247584881359660892057032697937072263044891518304826379825781197732337936258269311811811957742358961554718720 - (754624785364983105285358829703209794931190709953721955708307186972543302784794724238449375889734778771875178542332667052496218433236968607649637371 : Int) * 789705830296144190496406559548999035126256673339120406330285356571937714716339387181296290242104840353612709014507982832414461803810005485) * (312852393057807948157564480398001647793325487374919665064035864693888688391517741154564254456646909471631246585152225390021091886737009509520746161640039713341440 : Int) = (-62373537665092900079263867008319046519146388278071234752157316352623528619872361689393978627358438683539227501640552030629511134849634240042222868935770067882623 : Int) * 789705830296144190496406559548999035126256673339120406330285356571937714716339387181296290242104840353612709014507982832414461803810005485 * 4063018091659843482565772472701320101212019316557398247584881359660892057032697937072263044891518304826379825781197732337936258269311811811957742358961554718720 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082P07LogY) * q11EdgeS001G027082P07LogP6) / ((1 : Rat) - (q11EdgeS001G027082P07LogY ^ 2))))) = N3.frac (-62373537665092900079263867008319046519146388278071234752157316352623528619872361689393978627358438683539227501640552030629511134849634240042222868935770067882623) (312852393057807948157564480398001647793325487374919665064035864693888688391517741154564254456646909471631246585152225390021091886737009509520746161640039713341440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G027082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (312852393057807948157564480398001647793325487374919665064035864693888688391517741154564254456646909471631246585152225390021091886737009509520746161640039713341440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (29835929208546442809826324500847019938786076295368162638095461339367741431381010165649819799103442141688465746417257822992428959535313559486460319675449344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-62373537665092900079263867008319046519146388278071234752157316352623528619872361689393978627358438683539227501640552030629511134849634240042222868935770067882623 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 312852393057807948157564480398001647793325487374919665064035864693888688391517741154564254456646909471631246585152225390021091886737009509520746161640039713341440) * (29835929208546442809826324500847019938786076295368162638095461339367741431381010165649819799103442141688465746417257822992428959535313559486460319675449344000000000000000000000 : Int) = (14732286120830391521486408476502457745527101526268904601007974778996138224354891216488540276251430049512132263674897119716310151197861395243683680802794766556573071155771313073 : Int) * 312852393057807948157564480398001647793325487374919665064035864693888688391517741154564254456646909471631246585152225390021091886737009509520746161640039713341440 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082P07LogY) * q11EdgeS001G027082P07LogP6) / ((1 : Rat) - (q11EdgeS001G027082P07LogY ^ 2))))) + ((q11EdgeS001G027082P07LogK : Rat) * L2.lo)) = N3.frac (14732286120830391521486408476502457745527101526268904601007974778996138224354891216488540276251430049512132263674897119716310151197861395243683680802794766556573071155771313073) (29835929208546442809826324500847019938786076295368162638095461339367741431381010165649819799103442141688465746417257822992428959535313559486460319675449344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (789705830296144190496406559548999035126256673339120406330285356571937714716339387181296290242104840353612709014507982832414461803810005485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4063018091659843482565772472701320101212019316557398247584881359660892057032697937072263044891518304826379825781197732337936258269311811811957742358961554718720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (104284131019269316052521493466000549264441829124973221688011954897962896130505913718188084818882303157210415528384075130007030628912336503173582053880013237780480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-157444045317475348709771005252396050347111995119134281960044335191165242968919071570795100396122525082784172559300061244090951222857477064 : Int) * 4063018091659843482565772472701320101212019316557398247584881359660892057032697937072263044891518304826379825781197732337936258269311811811957742358961554718720 + (754624785364983105285358829703209794931190709953721955708307186972543302784794724238449375889734778771875178542332667052496218433236968607649637371 : Int) * 789705830296144190496406559548999035126256673339120406330285356571937714716339387181296290242104840353612709014507982832414461803810005485) * (104284131019269316052521493466000549264441829124973221688011954897962896130505913718188084818882303157210415528384075130007030628912336503173582053880013237780480 : Int) = (-20791179221658895954105886536701700419790697989883943794274814390481483104359530006921706746608572493217402781903227751044663968041183274134501458590064007909163 : Int) * 789705830296144190496406559548999035126256673339120406330285356571937714716339387181296290242104840353612709014507982832414461803810005485 * 4063018091659843482565772472701320101212019316557398247584881359660892057032697937072263044891518304826379825781197732337936258269311811811957742358961554718720 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P07LogY) * q11EdgeS001G027082P07LogP6) / ((1 : Rat) - (q11EdgeS001G027082P07LogY ^ 2))))) = N3.frac (-20791179221658895954105886536701700419790697989883943794274814390481483104359530006921706746608572493217402781903227751044663968041183274134501458590064007909163) (104284131019269316052521493466000549264441829124973221688011954897962896130505913718188084818882303157210415528384075130007030628912336503173582053880013237780480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (104284131019269316052521493466000549264441829124973221688011954897962896130505913718188084818882303157210415528384075130007030628912336503173582053880013237780480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (900770840885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (20856826203853863210504298693200109852888365824994644337602390979592579226101182743637616963776460631442083105676815026001406125782467300634716410776002647556096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-20791179221658895954105886536701700419790697989883943794274814390481483104359530006921706746608572493217402781903227751044663968041183274134501458590064007909163 : Int) * 900770840885 + (1 : Int) * 104284131019269316052521493466000549264441829124973221688011954897962896130505913718188084818882303157210415528384075130007030628912336503173582053880013237780480) * (20856826203853863210504298693200109852888365824994644337602390979592579226101182743637616963776460631442083105676815026001406125782467300634716410776002647556096 : Int) = (-4158235844308624771009627677606230489137648829828972122146144771983649405216146326292334740529613981509991307363321568312110854914801607149188555283627525892463 : Int) * 104284131019269316052521493466000549264441829124973221688011954897962896130505913718188084818882303157210415528384075130007030628912336503173582053880013237780480 * 900770840885 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P07LogY) * q11EdgeS001G027082P07LogP6) / ((1 : Rat) - (q11EdgeS001G027082P07LogY ^ 2))))) + ((q11EdgeS001G027082P07LogUp - q11EdgeS001G027082P07LogDown) / q11EdgeS001G027082P07LogDown)) = N3.frac (-4158235844308624771009627677606230489137648829828972122146144771983649405216146326292334740529613981509991307363321568312110854914801607149188555283627525892463) (20856826203853863210504298693200109852888365824994644337602390979592579226101182743637616963776460631442083105676815026001406125782467300634716410776002647556096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G027082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (20856826203853863210504298693200109852888365824994644337602390979592579226101182743637616963776460631442083105676815026001406125782467300634716410776002647556096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (9945309736182147603275441500282339979595358765122720879365153779789247143793670055216606599701147380562821915472419274330809653178437853162153439891816448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4158235844308624771009627677606230489137648829828972122146144771983649405216146326292334740529613981509991307363321568312110854914801607149188555283627525892463 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 20856826203853863210504298693200109852888365824994644337602390979592579226101182743637616963776460631442083105676815026001406125782467300634716410776002647556096) * (9945309736182147603275441500282339979595358765122720879365153779789247143793670055216606599701147380562821915472419274330809653178437853162153439891816448000000000000000000000 : Int) = (4910762040291532348466670569860261550266821556444933690288030366225250675014042752008747173783364037132780016288727589844257859825682622972641761283327974967112553684361160389 : Int) * 20856826203853863210504298693200109852888365824994644337602390979592579226101182743637616963776460631442083105676815026001406125782467300634716410776002647556096 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P07LogY) * q11EdgeS001G027082P07LogP6) / ((1 : Rat) - (q11EdgeS001G027082P07LogY ^ 2))))) + ((q11EdgeS001G027082P07LogUp - q11EdgeS001G027082P07LogDown) / q11EdgeS001G027082P07LogDown)) + ((q11EdgeS001G027082P07LogK : Rat) * L2.hi)) = N3.frac (4910762040291532348466670569860261550266821556444933690288030366225250675014042752008747173783364037132780016288727589844257859825682622972641761283327974967112553684361160389) (9945309736182147603275441500282339979595358765122720879365153779789247143793670055216606599701147380562821915472419274330809653178437853162153439891816448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (29835929208546442809826324500847019938786076295368162638095461339367741431381010165649819799103442141688465746417257822992428959535313559486460319675449344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (542913203083 : Int) * 29835929208546442809826324500847019938786076295368162638095461339367741431381010165649819799103442141688465746417257822992428959535313559486460319675449344000000000000000000000 ≤ (14732286120830391521486408476502457745527101526268904601007974778996138224354891216488540276251430049512132263674897119716310151197861395243683680802794766556573071155771313073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6410038152425801371444821507647314031189747157839925130464007723949247735591642738345224392034355590471891658355067200387179102856915337149745878320456306769590093699138715648 rfl
  have hInt115 : (14732286120830391521486408476502457745527101526268904601007974778996138224354891216488540276251430049512132263674897119716310151197861395243683680802794766556573071155771313073 : Int) * 1099511627776 < ((542913203083 : Int)+1) * 29835929208546442809826324500847019938786076295368162638095461339367741431381010165649819799103442141688465746417257822992428959535313559486460319675449344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23425891056120641438381502993199705907596329137528237507631453615418493695789367427304595407069086551216574088062190622605249856678398222336714441354993037230409906300861284351 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082P07LogY) * q11EdgeS001G027082P07LogP6) / ((1 : Rat) - (q11EdgeS001G027082P07LogY ^ 2))))) + ((q11EdgeS001G027082P07LogK : Rat) * L2.lo))) = N3.frac (542913203083) 1099511627776 := root129_rdn_cert (542913203083 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9945309736182147603275441500282339979595358765122720879365153779789247143793670055216606599701147380562821915472419274330809653178437853162153439891816448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((542913203085 : Int)-1) * 9945309736182147603275441500282339979595358765122720879365153779789247143793670055216606599701147380562821915472419274330809653178437853162153439891816448000000000000000000000 < (4910762040291532348466670569860261550266821556444933690288030366225250675014042752008747173783364037132780016288727589844257859825682622972641761283327974967112553684361160389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8392865499605381117662013310190787259583688555554111217633033060413177038089266364102423325723894742739219423942476349405500131309452768792626263892178336096125573981603364863 rfl
  have hInt119 : (4910762040291532348466670569860261550266821556444933690288030366225250675014042752008747173783364037132780016288727589844257859825682622972641761283327974967112553684361160389 : Int) * 1099511627776 ≤ (542913203085 : Int) * 9945309736182147603275441500282339979595358765122720879365153779789247143793670055216606599701147380562821915472419274330809653178437853162153439891816448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1552444236576766485613428190091552720011670209568609661732120719376070105704403691114183273977252637823602491529942924925309521868985084369527175999638111903874426018396635136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P07LogY) * q11EdgeS001G027082P07LogP6) / ((1 : Rat) - (q11EdgeS001G027082P07LogY ^ 2))))) + ((q11EdgeS001G027082P07LogUp - q11EdgeS001G027082P07LogDown) / q11EdgeS001G027082P07LogDown)) + ((q11EdgeS001G027082P07LogK : Rat) * L2.hi))) = N3.frac (542913203085) 1099511627776 := root129_rup_cert (542913203085 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G027082P07LogPositive.lo = N3.frac (542913203083) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G027082P07LogPositive.hi = N3.frac (542913203085) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (542913203083 : Int) * 1099511627776 = (542913203083 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082P07LogY) * q11EdgeS001G027082P07LogP6) / ((1 : Rat) - (q11EdgeS001G027082P07LogY ^ 2))))) + ((q11EdgeS001G027082P07LogK : Rat) * L2.lo))) = q11EdgeS001G027082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (542913203085 : Int) * 1099511627776 = (542913203085 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G027082P07LogY * q11EdgeS001G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P07LogY) * q11EdgeS001G027082P07LogP6) / ((1 : Rat) - (q11EdgeS001G027082P07LogY ^ 2))))) + ((q11EdgeS001G027082P07LogUp - q11EdgeS001G027082P07LogDown) / q11EdgeS001G027082P07LogDown)) + ((q11EdgeS001G027082P07LogK : Rat) * L2.hi))) = q11EdgeS001G027082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G027082P07LogValue : QI := ⟨((542913203083 : Rat) / 1099511627776), ((542913203085 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G027082P07LogValue_exact : logI q11EdgeS001G027082P07LogArgument = q11EdgeS001G027082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G027082P07LogArgument q11EdgeS001G027082P07LogK q11EdgeS001G027082P07LogPositive q11EdgeS001G027082P07LogValue q11EdgeS001G027082P07LogK_exact q11EdgeS001G027082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P07LogArgument = N3.frac (2513585709735978494628044179465917922169) (1534084247526289892836459724904469140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1534084247526289892836459724904469140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1534084247526289892836459724904469140624 rfl
  have hInt7 : (0 : Int) * 1534084247526289892836459724904469140625 < (2513585709735978494628044179465917922169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2513585709735978494628044179465917922168 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G027082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082P07LogPositive.lo = N3.frac (542913203083) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G027082P07LogPositive.hi = N3.frac (542913203085) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G027082P07LogValue.lo = N3.frac (542913203083) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G027082P07LogValue.hi = N3.frac (542913203085) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (542913203083 : Int) * 1099511627776 = (542913203083 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G027082P07LogPositive.lo = q11EdgeS001G027082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (542913203085 : Int) * 1099511627776 = (542913203085 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G027082P07LogPositive.hi = q11EdgeS001G027082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G027082P07AtanMagnitude : Rat := ((49920934895680090763 : Rat) / 4635295985937500000)
def q11EdgeS001G027082P07AtanReduced : Rat := ((4635295985937500000 : Rat) / 49920934895680090763)
def q11EdgeS001G027082P07AtanRatio : Rat := ((4635295985937500000 : Rat) / 49920934895680090763)
def q11EdgeS001G027082P07AtanDown : Rat := ((12761584507 : Rat) / 137438953472)
def q11EdgeS001G027082P07AtanUp : Rat := ((102092676057 : Rat) / 1099511627776)
def q11EdgeS001G027082P07AtanIndex : Nat := 0
theorem q11EdgeS001G027082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G027082P07AtanArgument = q11EdgeS001G027082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G027082P07AtanArgument = N3.frac (49920934895680090763) (4635295985937500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4635295985937500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4635295985937499999 rfl
  have hInt5 : (0 : Int) * 4635295985937500000 ≤ (49920934895680090763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49920934895680090763 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G027082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G027082P07AtanMagnitude = N3.frac (49920934895680090763) (4635295985937500000) := rfl
  have hInt8 : (4635295985937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4635295985937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49920934895680090763 : Int) * 4635295985937500000 = (49920934895680090763 : Int) * 4635295985937500000 := rfl
  have hBridge11 : q11EdgeS001G027082P07AtanArgument = q11EdgeS001G027082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G027082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G027082P07AtanMagnitude = q11EdgeS001G027082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G027082P07AtanMagnitude = N3.frac (49920934895680090763) (4635295985937500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4635295985937500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4635295985937499999 rfl
  have hInt5 : (1 : Int) * 4635295985937500000 < (49920934895680090763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45285638909742590762 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G027082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4635295985937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49920934895680090763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49920934895680090763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4635295985937500000 * (49920934895680090763 : Int) = (4635295985937500000 : Int) * 1 * (49920934895680090763 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G027082P07AtanMagnitude) = N3.frac (4635295985937500000) (49920934895680090763) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G027082P07AtanReduced = N3.frac (4635295985937500000) (49920934895680090763) := rfl
  have hInt14 : (49920934895680090763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (49920934895680090763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4635295985937500000 : Int) * 49920934895680090763 = (4635295985937500000 : Int) * 49920934895680090763 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G027082P07AtanMagnitude) = q11EdgeS001G027082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G027082P07AtanIndex_exact : atIdx q11EdgeS001G027082P07AtanReduced = q11EdgeS001G027082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G027082P07AtanReduced = N3.frac (4635295985937500000) (49920934895680090763) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (49920934895680090763 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49920934895680090762 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4635295985937500000 : Int) * 8 < (1 : Int) * 49920934895680090763 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12838567008180090762 rfl
  have hBridge13 : q11EdgeS001G027082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G027082P07AtanIndex]
theorem q11EdgeS001G027082P07AtanRatio_exact : (q11EdgeS001G027082P07AtanReduced - (q11EdgeS001G027082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G027082P07AtanReduced * ((q11EdgeS001G027082P07AtanIndex : Rat) / 4)) = q11EdgeS001G027082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G027082P07AtanReduced = N3.frac (4635295985937500000) (49920934895680090763) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G027082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G027082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G027082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G027082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (49920934895680090763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49920934895680090763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4635295985937500000 : Int) * 1 - (0 : Int) * 49920934895680090763) * (49920934895680090763 : Int) = (4635295985937500000 : Int) * 49920934895680090763 * 1 := rfl
  have hBridge16 : (q11EdgeS001G027082P07AtanReduced - ((q11EdgeS001G027082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (4635295985937500000) (49920934895680090763) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (49920934895680090763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4635295985937500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 49920934895680090763 * 1 := rfl
  have hBridge22 : (q11EdgeS001G027082P07AtanReduced * ((q11EdgeS001G027082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G027082P07AtanReduced * ((q11EdgeS001G027082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (49920934895680090763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49920934895680090763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4635295985937500000 : Int) * 1 * (49920934895680090763 : Int) = (4635295985937500000 : Int) * 49920934895680090763 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082P07AtanReduced - ((q11EdgeS001G027082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082P07AtanReduced * ((q11EdgeS001G027082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4635295985937500000) (49920934895680090763) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G027082P07AtanRatio = N3.frac (4635295985937500000) (49920934895680090763) := rfl
  have hInt35 : (49920934895680090763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (49920934895680090763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4635295985937500000 : Int) * 49920934895680090763 = (4635295985937500000 : Int) * 49920934895680090763 := rfl
  have hBridge38 : ((q11EdgeS001G027082P07AtanReduced - ((q11EdgeS001G027082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082P07AtanReduced * ((q11EdgeS001G027082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G027082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G027082P07AtanDown_exact : rdn q11EdgeS001G027082P07AtanRatio = q11EdgeS001G027082P07AtanDown := by
  have hBridge1 : q11EdgeS001G027082P07AtanRatio = N3.frac (4635295985937500000) (49920934895680090763) := rfl
  have hInt2 : 0 < (49920934895680090763 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (102092676056 : Int) * 49920934895680090763 ≤ (4635295985937500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4365770324363129272 rfl
  have hInt4 : (4635295985937500000 : Int) * 1099511627776 < ((102092676056 : Int)+1) * 49920934895680090763 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45555164571316961490 rfl
  have hBridge5 : (rdn q11EdgeS001G027082P07AtanRatio) = N3.frac (102092676056) 1099511627776 := root129_rdn_cert (102092676056 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082P07AtanDown = N3.frac (12761584507) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102092676056 : Int) * 137438953472 = (12761584507 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G027082P07AtanRatio) = q11EdgeS001G027082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G027082P07AtanUp_exact : rup q11EdgeS001G027082P07AtanRatio = q11EdgeS001G027082P07AtanUp := by
  have hBridge1 : q11EdgeS001G027082P07AtanRatio = N3.frac (4635295985937500000) (49920934895680090763) := rfl
  have hInt2 : 0 < (49920934895680090763 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((102092676057 : Int)-1) * 49920934895680090763 < (4635295985937500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4365770324363129271 rfl
  have hInt4 : (4635295985937500000 : Int) * 1099511627776 ≤ (102092676057 : Int) * 49920934895680090763 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45555164571316961491 rfl
  have hBridge5 : (rup q11EdgeS001G027082P07AtanRatio) = N3.frac (102092676057) 1099511627776 := root129_rup_cert (102092676057 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082P07AtanUp = N3.frac (102092676057) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102092676057 : Int) * 1099511627776 = (102092676057 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G027082P07AtanRatio) = q11EdgeS001G027082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G027082P07AtanH0 : Rat := ((1187025705625415414219236260618998382604577485645753162458974056939743766812796148449837082166823467481706249829691 : Rat) / (495 * 2 ^ 370))
def q11EdgeS001G027082P07AtanH1 : Rat := ((20898929823678460595130528101075317666100476485957501965285680641019545826980970498171550861 : Rat) / (495 * 2 ^ 296))
def q11EdgeS001G027082P07AtanH2 : Rat := ((663176855427915281260409212870213629192094943544834473917252243556971 : Rat) / (495 * 2 ^ 222))
def q11EdgeS001G027082P07AtanH3 : Rat := ((35089176120751148640204244448081959682447028175 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G027082P07AtanH4 : Rat := ((206318402894100667505183 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G027082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082P07AtanP1 : Rat := ((162858039129302433049 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G027082P07AtanP2 : Rat := ((26522740909041402385296981014391127436401 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G027082P07AtanP3 : Rat := ((4319441576781015092946688091317901582886496938483867308016649 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G027082P07AtanP4 : Rat := ((703455785328138355757494551086684026437809418577338657474254159652733618299832801 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G027082P07AtanP5 : Rat := ((114563429812704128724673248384305062430154068889128141902967674015301409985392629768782890959196640249 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G027082P07AtanP6 : Rat := ((18657575535224461904524842361695781298760418884421079341322469042913492747930829895388535617021687954808802677622061189201 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G027082P07AtanH6_exact : hsum (-q11EdgeS001G027082P07AtanDown ^ 2) 6 0 = q11EdgeS001G027082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G027082P07AtanDown = N3.frac (12761584507) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12761584507 : Int) * (12761584507 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (162858039129302433049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanDown) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P07AtanDown ^ 2) = (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanDown) := pow_two q11EdgeS001G027082P07AtanDown
  have hBridge8 : (q11EdgeS001G027082P07AtanDown ^ 2) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P07AtanDown ^ 2)) = N3.frac (-162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G027082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G027082P07AtanH5_exact : hsum (-q11EdgeS001G027082P07AtanDown ^ 2) 5 1 = q11EdgeS001G027082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G027082P07AtanDown = N3.frac (12761584507) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12761584507 : Int) * (12761584507 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (162858039129302433049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanDown) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P07AtanDown ^ 2) = (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanDown) := pow_two q11EdgeS001G027082P07AtanDown
  have hBridge8 : (q11EdgeS001G027082P07AtanDown ^ 2) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P07AtanDown ^ 2)) = N3.frac (-162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-162858039129302433049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P07AtanDown ^ 2)) * q11EdgeS001G027082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082P07AtanDown ^ 2)) * q11EdgeS001G027082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082P07AtanDown ^ 2)) * q11EdgeS001G027082P07AtanH6)) = q11EdgeS001G027082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P07AtanDown ^ 2) 5 0 q11EdgeS001G027082P07AtanH6 q11EdgeS001G027082P07AtanH5 q11EdgeS001G027082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d87ed8b0a32e1728 : q11EdgeS001G027082P07AtanH4 = N3.frac (206318402894100667505183) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G027082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P07AtanH4_exact : hsum (-q11EdgeS001G027082P07AtanDown ^ 2) 4 2 = q11EdgeS001G027082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G027082P07AtanDown = N3.frac (12761584507) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12761584507 : Int) * (12761584507 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (162858039129302433049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanDown) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P07AtanDown ^ 2) = (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanDown) := pow_two q11EdgeS001G027082P07AtanDown
  have hBridge8 : (q11EdgeS001G027082P07AtanDown ^ 2) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P07AtanDown ^ 2)) = N3.frac (-162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P07AtanH4 = N3.frac (206318402894100667505183) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d87ed8b0a32e1728
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-162858039129302433049 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-162858039129302433049 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P07AtanDown ^ 2)) * q11EdgeS001G027082P07AtanH5) = N3.frac (-162858039129302433049) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-162858039129302433049 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206318402894100667505183 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082P07AtanDown ^ 2)) * q11EdgeS001G027082P07AtanH5)) = N3.frac (206318402894100667505183) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206318402894100667505183 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206318402894100667505183 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082P07AtanDown ^ 2)) * q11EdgeS001G027082P07AtanH5)) = q11EdgeS001G027082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P07AtanDown ^ 2) 4 1 q11EdgeS001G027082P07AtanH5 q11EdgeS001G027082P07AtanH4 q11EdgeS001G027082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c6a7b4a1889e516f : q11EdgeS001G027082P07AtanH3 = N3.frac (35089176120751148640204244448081959682447028175) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G027082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P07AtanH3_exact : hsum (-q11EdgeS001G027082P07AtanDown ^ 2) 3 3 = q11EdgeS001G027082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G027082P07AtanDown = N3.frac (12761584507) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12761584507 : Int) * (12761584507 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (162858039129302433049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanDown) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P07AtanDown ^ 2) = (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanDown) := pow_two q11EdgeS001G027082P07AtanDown
  have hBridge8 : (q11EdgeS001G027082P07AtanDown ^ 2) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P07AtanDown ^ 2)) = N3.frac (-162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P07AtanH3 = N3.frac (35089176120751148640204244448081959682447028175) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c6a7b4a1889e516f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P07AtanH4 = N3.frac (206318402894100667505183) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d87ed8b0a32e1728
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-162858039129302433049 : Int) * (206318402894100667505183 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-33600610531622630855476185113292134717992967 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P07AtanDown ^ 2)) * q11EdgeS001G027082P07AtanH4) = N3.frac (-33600610531622630855476185113292134717992967) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-33600610531622630855476185113292134717992967 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35089176120751148640204244448081959682447028175 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082P07AtanDown ^ 2)) * q11EdgeS001G027082P07AtanH4)) = N3.frac (35089176120751148640204244448081959682447028175) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35089176120751148640204244448081959682447028175 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35089176120751148640204244448081959682447028175 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082P07AtanDown ^ 2)) * q11EdgeS001G027082P07AtanH4)) = q11EdgeS001G027082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P07AtanDown ^ 2) 3 2 q11EdgeS001G027082P07AtanH4 q11EdgeS001G027082P07AtanH3 q11EdgeS001G027082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_20cbd329e788c7f1 : q11EdgeS001G027082P07AtanH2 = N3.frac (663176855427915281260409212870213629192094943544834473917252243556971) (((495 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G027082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P07AtanH2_exact : hsum (-q11EdgeS001G027082P07AtanDown ^ 2) 2 4 = q11EdgeS001G027082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G027082P07AtanDown = N3.frac (12761584507) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12761584507 : Int) * (12761584507 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (162858039129302433049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanDown) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P07AtanDown ^ 2) = (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanDown) := pow_two q11EdgeS001G027082P07AtanDown
  have hBridge8 : (q11EdgeS001G027082P07AtanDown ^ 2) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P07AtanDown ^ 2)) = N3.frac (-162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P07AtanH2 = N3.frac (663176855427915281260409212870213629192094943544834473917252243556971) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_20cbd329e788c7f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P07AtanH3 = N3.frac (35089176120751148640204244448081959682447028175) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c6a7b4a1889e516f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-162858039129302433049 : Int) * (35089176120751148640204244448081959682447028175 : Int) * (((99 * 2 ^ 222 : Nat) : Int) : Int) = (-816364916812610731519882106704445996084876182608938998012422022225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P07AtanDown ^ 2)) * q11EdgeS001G027082P07AtanH3) = N3.frac (-816364916812610731519882106704445996084876182608938998012422022225) (((99 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 222 : Nat) : Int) + (-816364916812610731519882106704445996084876182608938998012422022225 : Int) * 5) * (((495 * 2 ^ 222 : Nat) : Int) : Int) = (663176855427915281260409212870213629192094943544834473917252243556971 : Int) * 5 * ((99 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082P07AtanDown ^ 2)) * q11EdgeS001G027082P07AtanH3)) = N3.frac (663176855427915281260409212870213629192094943544834473917252243556971) (((495 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (663176855427915281260409212870213629192094943544834473917252243556971 : Int) * ((495 * 2 ^ 222 : Nat) : Int) = (663176855427915281260409212870213629192094943544834473917252243556971 : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082P07AtanDown ^ 2)) * q11EdgeS001G027082P07AtanH3)) = q11EdgeS001G027082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P07AtanDown ^ 2) 2 3 q11EdgeS001G027082P07AtanH3 q11EdgeS001G027082P07AtanH2 q11EdgeS001G027082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c7e2903770f9b329 : q11EdgeS001G027082P07AtanH1 = N3.frac (20898929823678460595130528101075317666100476485957501965285680641019545826980970498171550861) (((495 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G027082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P07AtanH1_exact : hsum (-q11EdgeS001G027082P07AtanDown ^ 2) 1 5 = q11EdgeS001G027082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G027082P07AtanDown = N3.frac (12761584507) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12761584507 : Int) * (12761584507 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (162858039129302433049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanDown) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P07AtanDown ^ 2) = (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanDown) := pow_two q11EdgeS001G027082P07AtanDown
  have hBridge8 : (q11EdgeS001G027082P07AtanDown ^ 2) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P07AtanDown ^ 2)) = N3.frac (-162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P07AtanH1 = N3.frac (20898929823678460595130528101075317666100476485957501965285680641019545826980970498171550861) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c7e2903770f9b329
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P07AtanH2 = N3.frac (663176855427915281260409212870213629192094943544834473917252243556971) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_20cbd329e788c7f1
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-162858039129302433049 : Int) * (663176855427915281260409212870213629192094943544834473917252243556971 : Int) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (-108003682270927169512818060646394619742791323722465619399517742947511326828439284344734579 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P07AtanDown ^ 2)) * q11EdgeS001G027082P07AtanH2) = N3.frac (-108003682270927169512818060646394619742791323722465619399517742947511326828439284344734579) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 296 : Nat) : Int) + (-108003682270927169512818060646394619742791323722465619399517742947511326828439284344734579 : Int) * 3) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (20898929823678460595130528101075317666100476485957501965285680641019545826980970498171550861 : Int) * 3 * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082P07AtanDown ^ 2)) * q11EdgeS001G027082P07AtanH2)) = N3.frac (20898929823678460595130528101075317666100476485957501965285680641019545826980970498171550861) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (20898929823678460595130528101075317666100476485957501965285680641019545826980970498171550861 : Int) * ((495 * 2 ^ 296 : Nat) : Int) = (20898929823678460595130528101075317666100476485957501965285680641019545826980970498171550861 : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082P07AtanDown ^ 2)) * q11EdgeS001G027082P07AtanH2)) = q11EdgeS001G027082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P07AtanDown ^ 2) 1 4 q11EdgeS001G027082P07AtanH2 q11EdgeS001G027082P07AtanH1 q11EdgeS001G027082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ed5beb1a8f9b1b2b : q11EdgeS001G027082P07AtanH0 = N3.frac (1187025705625415414219236260618998382604577485645753162458974056939743766812796148449837082166823467481706249829691) (((495 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G027082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P07AtanH0_exact : hsum (-q11EdgeS001G027082P07AtanDown ^ 2) 0 6 = q11EdgeS001G027082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G027082P07AtanDown = N3.frac (12761584507) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12761584507 : Int) * (12761584507 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (162858039129302433049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanDown) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P07AtanDown ^ 2) = (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanDown) := pow_two q11EdgeS001G027082P07AtanDown
  have hBridge8 : (q11EdgeS001G027082P07AtanDown ^ 2) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P07AtanDown ^ 2)) = N3.frac (-162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P07AtanH0 = N3.frac (1187025705625415414219236260618998382604577485645753162458974056939743766812796148449837082166823467481706249829691) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ed5beb1a8f9b1b2b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P07AtanH1 = N3.frac (20898929823678460595130528101075317666100476485957501965285680641019545826980970498171550861) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c7e2903770f9b329
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-162858039129302433049 : Int) * (20898929823678460595130528101075317666100476485957501965285680641019545826980970498171550861 : Int) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (-3403558730985172333383664281580769831608484744896013605137590710502343837296579373042666134448092711120950805189 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P07AtanDown ^ 2)) * q11EdgeS001G027082P07AtanH1) = N3.frac (-3403558730985172333383664281580769831608484744896013605137590710502343837296579373042666134448092711120950805189) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 370 : Nat) : Int) + (-3403558730985172333383664281580769831608484744896013605137590710502343837296579373042666134448092711120950805189 : Int) * 1) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (1187025705625415414219236260618998382604577485645753162458974056939743766812796148449837082166823467481706249829691 : Int) * 1 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082P07AtanDown ^ 2)) * q11EdgeS001G027082P07AtanH1)) = N3.frac (1187025705625415414219236260618998382604577485645753162458974056939743766812796148449837082166823467481706249829691) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1187025705625415414219236260618998382604577485645753162458974056939743766812796148449837082166823467481706249829691 : Int) * ((495 * 2 ^ 370 : Nat) : Int) = (1187025705625415414219236260618998382604577485645753162458974056939743766812796148449837082166823467481706249829691 : Int) * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082P07AtanDown ^ 2)) * q11EdgeS001G027082P07AtanH1)) = q11EdgeS001G027082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P07AtanDown ^ 2) 0 5 q11EdgeS001G027082P07AtanH1 q11EdgeS001G027082P07AtanH0 q11EdgeS001G027082P07AtanH1_exact hBridge33
theorem q11EdgeS001G027082P07AtanP0_exact : (q11EdgeS001G027082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G027082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G027082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3cc5e3b43452eb32 : q11EdgeS001G027082P07AtanP1 = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G027082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P07AtanP1_exact : (q11EdgeS001G027082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G027082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G027082P07AtanP1 = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3cc5e3b43452eb32
  have hBridge2 : q11EdgeS001G027082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082P07AtanDown = N3.frac (12761584507) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12761584507 : Int) * (12761584507 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (162858039129302433049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanDown) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P07AtanDown ^ 2) = (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanDown) := pow_two q11EdgeS001G027082P07AtanDown
  have hBridge10 : (q11EdgeS001G027082P07AtanDown ^ 2) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (162858039129302433049 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (162858039129302433049 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P07AtanP0 * (q11EdgeS001G027082P07AtanDown ^ 2)) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (162858039129302433049 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (162858039129302433049 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P07AtanP0 * (q11EdgeS001G027082P07AtanDown ^ 2)) = q11EdgeS001G027082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P07AtanDown ^ 2) 0 q11EdgeS001G027082P07AtanP0 q11EdgeS001G027082P07AtanP1 q11EdgeS001G027082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d4ec079e5df40c94 : q11EdgeS001G027082P07AtanP2 = N3.frac (26522740909041402385296981014391127436401) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G027082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P07AtanP2_exact : (q11EdgeS001G027082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G027082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G027082P07AtanP2 = N3.frac (26522740909041402385296981014391127436401) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d4ec079e5df40c94
  have hBridge2 : q11EdgeS001G027082P07AtanP1 = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3cc5e3b43452eb32
  have hBridge3 : q11EdgeS001G027082P07AtanDown = N3.frac (12761584507) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12761584507 : Int) * (12761584507 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (162858039129302433049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanDown) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P07AtanDown ^ 2) = (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanDown) := pow_two q11EdgeS001G027082P07AtanDown
  have hBridge10 : (q11EdgeS001G027082P07AtanDown ^ 2) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (162858039129302433049 : Int) * (162858039129302433049 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (26522740909041402385296981014391127436401 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P07AtanP1 * (q11EdgeS001G027082P07AtanDown ^ 2)) = N3.frac (26522740909041402385296981014391127436401) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26522740909041402385296981014391127436401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (26522740909041402385296981014391127436401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P07AtanP1 * (q11EdgeS001G027082P07AtanDown ^ 2)) = q11EdgeS001G027082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P07AtanDown ^ 2) 1 q11EdgeS001G027082P07AtanP1 q11EdgeS001G027082P07AtanP2 q11EdgeS001G027082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5b88b14a3c8a6261 : q11EdgeS001G027082P07AtanP3 = N3.frac (4319441576781015092946688091317901582886496938483867308016649) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G027082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P07AtanP3_exact : (q11EdgeS001G027082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G027082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G027082P07AtanP3 = N3.frac (4319441576781015092946688091317901582886496938483867308016649) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5b88b14a3c8a6261
  have hBridge2 : q11EdgeS001G027082P07AtanP2 = N3.frac (26522740909041402385296981014391127436401) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d4ec079e5df40c94
  have hBridge3 : q11EdgeS001G027082P07AtanDown = N3.frac (12761584507) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12761584507 : Int) * (12761584507 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (162858039129302433049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanDown) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P07AtanDown ^ 2) = (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanDown) := pow_two q11EdgeS001G027082P07AtanDown
  have hBridge10 : (q11EdgeS001G027082P07AtanDown ^ 2) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26522740909041402385296981014391127436401 : Int) * (162858039129302433049 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (4319441576781015092946688091317901582886496938483867308016649 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P07AtanP2 * (q11EdgeS001G027082P07AtanDown ^ 2)) = N3.frac (4319441576781015092946688091317901582886496938483867308016649) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4319441576781015092946688091317901582886496938483867308016649 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (4319441576781015092946688091317901582886496938483867308016649 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P07AtanP2 * (q11EdgeS001G027082P07AtanDown ^ 2)) = q11EdgeS001G027082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P07AtanDown ^ 2) 2 q11EdgeS001G027082P07AtanP2 q11EdgeS001G027082P07AtanP3 q11EdgeS001G027082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_73eaf5721b27883e : q11EdgeS001G027082P07AtanP4 = N3.frac (703455785328138355757494551086684026437809418577338657474254159652733618299832801) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G027082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P07AtanP4_exact : (q11EdgeS001G027082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G027082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G027082P07AtanP4 = N3.frac (703455785328138355757494551086684026437809418577338657474254159652733618299832801) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_73eaf5721b27883e
  have hBridge2 : q11EdgeS001G027082P07AtanP3 = N3.frac (4319441576781015092946688091317901582886496938483867308016649) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5b88b14a3c8a6261
  have hBridge3 : q11EdgeS001G027082P07AtanDown = N3.frac (12761584507) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12761584507 : Int) * (12761584507 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (162858039129302433049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanDown) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P07AtanDown ^ 2) = (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanDown) := pow_two q11EdgeS001G027082P07AtanDown
  have hBridge10 : (q11EdgeS001G027082P07AtanDown ^ 2) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4319441576781015092946688091317901582886496938483867308016649 : Int) * (162858039129302433049 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (703455785328138355757494551086684026437809418577338657474254159652733618299832801 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P07AtanP3 * (q11EdgeS001G027082P07AtanDown ^ 2)) = N3.frac (703455785328138355757494551086684026437809418577338657474254159652733618299832801) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (703455785328138355757494551086684026437809418577338657474254159652733618299832801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (703455785328138355757494551086684026437809418577338657474254159652733618299832801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P07AtanP3 * (q11EdgeS001G027082P07AtanDown ^ 2)) = q11EdgeS001G027082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P07AtanDown ^ 2) 3 q11EdgeS001G027082P07AtanP3 q11EdgeS001G027082P07AtanP4 q11EdgeS001G027082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2e5b9e395598d1a6 : q11EdgeS001G027082P07AtanP5 = N3.frac (114563429812704128724673248384305062430154068889128141902967674015301409985392629768782890959196640249) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G027082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P07AtanP5_exact : (q11EdgeS001G027082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G027082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G027082P07AtanP5 = N3.frac (114563429812704128724673248384305062430154068889128141902967674015301409985392629768782890959196640249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2e5b9e395598d1a6
  have hBridge2 : q11EdgeS001G027082P07AtanP4 = N3.frac (703455785328138355757494551086684026437809418577338657474254159652733618299832801) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_73eaf5721b27883e
  have hBridge3 : q11EdgeS001G027082P07AtanDown = N3.frac (12761584507) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12761584507 : Int) * (12761584507 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (162858039129302433049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanDown) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P07AtanDown ^ 2) = (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanDown) := pow_two q11EdgeS001G027082P07AtanDown
  have hBridge10 : (q11EdgeS001G027082P07AtanDown ^ 2) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (703455785328138355757494551086684026437809418577338657474254159652733618299832801 : Int) * (162858039129302433049 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (114563429812704128724673248384305062430154068889128141902967674015301409985392629768782890959196640249 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P07AtanP4 * (q11EdgeS001G027082P07AtanDown ^ 2)) = N3.frac (114563429812704128724673248384305062430154068889128141902967674015301409985392629768782890959196640249) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114563429812704128724673248384305062430154068889128141902967674015301409985392629768782890959196640249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (114563429812704128724673248384305062430154068889128141902967674015301409985392629768782890959196640249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P07AtanP4 * (q11EdgeS001G027082P07AtanDown ^ 2)) = q11EdgeS001G027082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P07AtanDown ^ 2) 4 q11EdgeS001G027082P07AtanP4 q11EdgeS001G027082P07AtanP5 q11EdgeS001G027082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_382236e9f452ede9 : q11EdgeS001G027082P07AtanP6 = N3.frac (18657575535224461904524842361695781298760418884421079341322469042913492747930829895388535617021687954808802677622061189201) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G027082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P07AtanP6_exact : (q11EdgeS001G027082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G027082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G027082P07AtanP6 = N3.frac (18657575535224461904524842361695781298760418884421079341322469042913492747930829895388535617021687954808802677622061189201) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_382236e9f452ede9
  have hBridge2 : q11EdgeS001G027082P07AtanP5 = N3.frac (114563429812704128724673248384305062430154068889128141902967674015301409985392629768782890959196640249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2e5b9e395598d1a6
  have hBridge3 : q11EdgeS001G027082P07AtanDown = N3.frac (12761584507) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12761584507 : Int) * (12761584507 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (162858039129302433049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanDown) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P07AtanDown ^ 2) = (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanDown) := pow_two q11EdgeS001G027082P07AtanDown
  have hBridge10 : (q11EdgeS001G027082P07AtanDown ^ 2) = N3.frac (162858039129302433049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (114563429812704128724673248384305062430154068889128141902967674015301409985392629768782890959196640249 : Int) * (162858039129302433049 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (18657575535224461904524842361695781298760418884421079341322469042913492747930829895388535617021687954808802677622061189201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P07AtanP5 * (q11EdgeS001G027082P07AtanDown ^ 2)) = N3.frac (18657575535224461904524842361695781298760418884421079341322469042913492747930829895388535617021687954808802677622061189201) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18657575535224461904524842361695781298760418884421079341322469042913492747930829895388535617021687954808802677622061189201 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (18657575535224461904524842361695781298760418884421079341322469042913492747930829895388535617021687954808802677622061189201 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P07AtanP5 * (q11EdgeS001G027082P07AtanDown ^ 2)) = q11EdgeS001G027082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P07AtanDown ^ 2) 5 q11EdgeS001G027082P07AtanP5 q11EdgeS001G027082P07AtanP6 q11EdgeS001G027082P07AtanP5_exact hBridge19
def q11EdgeS001G027082P07AtanSeries : QI := ⟨((3719869943562543799089504056248579000592040554424318605089848975168330247816864689986509430236999453833657751350622565920516608391069614070926723739 : Rat) / (6435 * 2 ^ 481)), ((3719869943599320199492578598483729885697224995213003823020718672401601551952205852075244152073718148073982319995520918769905612889331823362526098789 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS001G027082P07AtanShifted : QI := ⟨((3719869943562543799089504056248579000592040554424318605089848975168330247816864689986509430236999453833657751350622565920516608391069614070926723739 : Rat) / (6435 * 2 ^ 481)), ((3719869943599320199492578598483729885697224995213003823020718672401601551952205852075244152073718148073982319995520918769905612889331823362526098789 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS001G027082P07AtanPositive : QI := ⟨((1132771740613868868440314435849936646519029981008121821444836144798701027323828591312778008925991966118583326595283710276593869103004788656738742308791650000966127 : Rat) / (122737884521484375 * 2 ^ 481)), ((1132771740614570322614431697001211994899969278160180908620315880892484638577435919964981137611557354071293788524166958819255991209860652713801300526507146086313489 : Rat) / (122737884521484375 * 2 ^ 481))⟩
def q11EdgeS001G027082P07AtanValue : QI := ⟨((1625308043499 : Rat) / 1099511627776), ((1625308043501 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0bcb6400967b8b1e : q11EdgeS001G027082P07AtanSeries.lo = N3.frac (3719869943562543799089504056248579000592040554424318605089848975168330247816864689986509430236999453833657751350622565920516608391069614070926723739) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G027082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b22cd991be333bb6 : q11EdgeS001G027082P07AtanSeries.hi = N3.frac (3719869943599320199492578598483729885697224995213003823020718672401601551952205852075244152073718148073982319995520918769905612889331823362526098789) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G027082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P07AtanSeries_exact : atser q11EdgeS001G027082P07AtanRatio = q11EdgeS001G027082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G027082P07AtanRatio q11EdgeS001G027082P07AtanDown q11EdgeS001G027082P07AtanUp q11EdgeS001G027082P07AtanH0 q11EdgeS001G027082P07AtanP6 q11EdgeS001G027082P07AtanSeries
    q11EdgeS001G027082P07AtanDown_exact q11EdgeS001G027082P07AtanUp_exact q11EdgeS001G027082P07AtanH0_exact q11EdgeS001G027082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P07AtanDown = N3.frac (12761584507) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G027082P07AtanUp = N3.frac (102092676057) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G027082P07AtanH0 = N3.frac (1187025705625415414219236260618998382604577485645753162458974056939743766812796148449837082166823467481706249829691) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ed5beb1a8f9b1b2b
  have hBridge7 : q11EdgeS001G027082P07AtanP6 = N3.frac (18657575535224461904524842361695781298760418884421079341322469042913492747930829895388535617021687954808802677622061189201) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_382236e9f452ede9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (12761584507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12761584507 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G027082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (12761584507 : Int) * (1187025705625415414219236260618998382604577485645753162458974056939743766812796148449837082166823467481706249829691 : Int) * (((495 * 2 ^ 407 : Nat) : Int) : Int) = (15148328854320044095539192964888023989304634348097858448382697348157169887108000097406712974454220352018560783751656054197337 : Int) * 137438953472 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanH0) = N3.frac (15148328854320044095539192964888023989304634348097858448382697348157169887108000097406712974454220352018560783751656054197337) (((495 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12761584507 : Int) * (18657575535224461904524842361695781298760418884421079341322469042913492747930829895388535617021687954808802677622061189201 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (238100226888502725808195941479634172869521299940258269786438585829031947193250935100642766875601658487076532397961811673513477308907 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanP6) = N3.frac (238100226888502725808195941479634172869521299940258269786438585829031947193250935100642766875601658487076532397961811673513477308907) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (238100226888502725808195941479634172869521299940258269786438585829031947193250935100642766875601658487076532397961811673513477308907 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (238100226888502725808195941479634172869521299940258269786438585829031947193250935100642766875601658487076532397961811673513477308907 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanP6) / (13 : Rat)) = N3.frac (238100226888502725808195941479634172869521299940258269786438585829031947193250935100642766875601658487076532397961811673513477308907) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((15148328854320044095539192964888023989304634348097858448382697348157169887108000097406712974454220352018560783751656054197337 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (238100226888502725808195941479634172869521299940258269786438585829031947193250935100642766875601658487076532397961811673513477308907 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (3719869943562543799089504056248579000592040554424318605089848975168330247816864689986509430236999453833657751350622565920516608391069614070926723739 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanH0) - ((q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanP6) / (13 : Rat))) = N3.frac (3719869943562543799089504056248579000592040554424318605089848975168330247816864689986509430236999453833657751350622565920516608391069614070926723739) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((15148328854320044095539192964888023989304634348097858448382697348157169887108000097406712974454220352018560783751656054197337 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (238100226888502725808195941479634172869521299940258269786438585829031947193250935100642766875601658487076532397961811673513477308907 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (3719869943562779518314123673947129114574105392255459431176789830855418822016835431614230748662749090172864596992524771687590590584626392413462541669 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanH0) + ((q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanP6) / (13 : Rat))) = N3.frac (3719869943562779518314123673947129114574105392255459431176789830855418822016835431614230748662749090172864596992524771687590590584626392413462541669) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((102092676057 : Int) * 137438953472 - (12761584507 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G027082P07AtanUp - q11EdgeS001G027082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((3719869943562779518314123673947129114574105392255459431176789830855418822016835431614230748662749090172864596992524771687590590584626392413462541669 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 481 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (3719869943599320199492578598483729885697224995213003823020718672401601551952205852075244152073718148073982319995520918769905612889331823362526098789 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanH0) + ((q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G027082P07AtanUp - q11EdgeS001G027082P07AtanDown)) = N3.frac (3719869943599320199492578598483729885697224995213003823020718672401601551952205852075244152073718148073982319995520918769905612889331823362526098789) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G027082P07AtanSeries.lo = N3.frac (3719869943562543799089504056248579000592040554424318605089848975168330247816864689986509430236999453833657751350622565920516608391069614070926723739) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0bcb6400967b8b1e
  have hBridge52 : q11EdgeS001G027082P07AtanSeries.hi = N3.frac (3719869943599320199492578598483729885697224995213003823020718672401601551952205852075244152073718148073982319995520918769905612889331823362526098789) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b22cd991be333bb6
  have hInt53 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (3719869943562543799089504056248579000592040554424318605089848975168330247816864689986509430236999453833657751350622565920516608391069614070926723739 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (3719869943562543799089504056248579000592040554424318605089848975168330247816864689986509430236999453833657751350622565920516608391069614070926723739 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanH0) - ((q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanP6) / (13 : Rat))) = q11EdgeS001G027082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (3719869943599320199492578598483729885697224995213003823020718672401601551952205852075244152073718148073982319995520918769905612889331823362526098789 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (3719869943599320199492578598483729885697224995213003823020718672401601551952205852075244152073718148073982319995520918769905612889331823362526098789 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanH0) + ((q11EdgeS001G027082P07AtanDown * q11EdgeS001G027082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G027082P07AtanUp - q11EdgeS001G027082P07AtanDown)) = q11EdgeS001G027082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dc2bbc3513ab8cc9 : q11EdgeS001G027082P07AtanShifted.lo = N3.frac (3719869943562543799089504056248579000592040554424318605089848975168330247816864689986509430236999453833657751350622565920516608391069614070926723739) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G027082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b9fab8bba7951405 : q11EdgeS001G027082P07AtanShifted.hi = N3.frac (3719869943599320199492578598483729885697224995213003823020718672401601551952205852075244152073718148073982319995520918769905612889331823362526098789) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G027082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P07AtanShifted_exact : atanS q11EdgeS001G027082P07AtanReduced = q11EdgeS001G027082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G027082P07AtanReduced q11EdgeS001G027082P07AtanRatio q11EdgeS001G027082P07AtanIndex q11EdgeS001G027082P07AtanSeries q11EdgeS001G027082P07AtanShifted
    q11EdgeS001G027082P07AtanIndex_exact q11EdgeS001G027082P07AtanRatio_exact q11EdgeS001G027082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P07AtanSeries.lo = N3.frac (3719869943562543799089504056248579000592040554424318605089848975168330247816864689986509430236999453833657751350622565920516608391069614070926723739) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0bcb6400967b8b1e
  have hBridge5 : q11EdgeS001G027082P07AtanSeries.hi = N3.frac (3719869943599320199492578598483729885697224995213003823020718672401601551952205852075244152073718148073982319995520918769905612889331823362526098789) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b22cd991be333bb6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (3719869943562543799089504056248579000592040554424318605089848975168330247816864689986509430236999453833657751350622565920516608391069614070926723739 : Int) * 1) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (3719869943562543799089504056248579000592040554424318605089848975168330247816864689986509430236999453833657751350622565920516608391069614070926723739 : Int) * 1 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G027082P07AtanSeries.lo) = N3.frac (3719869943562543799089504056248579000592040554424318605089848975168330247816864689986509430236999453833657751350622565920516608391069614070926723739) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (3719869943599320199492578598483729885697224995213003823020718672401601551952205852075244152073718148073982319995520918769905612889331823362526098789 : Int) * 1) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (3719869943599320199492578598483729885697224995213003823020718672401601551952205852075244152073718148073982319995520918769905612889331823362526098789 : Int) * 1 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G027082P07AtanSeries.hi) = N3.frac (3719869943599320199492578598483729885697224995213003823020718672401601551952205852075244152073718148073982319995520918769905612889331823362526098789) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G027082P07AtanShifted.lo = N3.frac (3719869943562543799089504056248579000592040554424318605089848975168330247816864689986509430236999453833657751350622565920516608391069614070926723739) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dc2bbc3513ab8cc9
  have hBridge17 : q11EdgeS001G027082P07AtanShifted.hi = N3.frac (3719869943599320199492578598483729885697224995213003823020718672401601551952205852075244152073718148073982319995520918769905612889331823362526098789) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b9fab8bba7951405
  have hInt18 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (3719869943562543799089504056248579000592040554424318605089848975168330247816864689986509430236999453833657751350622565920516608391069614070926723739 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (3719869943562543799089504056248579000592040554424318605089848975168330247816864689986509430236999453833657751350622565920516608391069614070926723739 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G027082P07AtanSeries.lo) = q11EdgeS001G027082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (3719869943599320199492578598483729885697224995213003823020718672401601551952205852075244152073718148073982319995520918769905612889331823362526098789 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (3719869943599320199492578598483729885697224995213003823020718672401601551952205852075244152073718148073982319995520918769905612889331823362526098789 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G027082P07AtanSeries.hi) = q11EdgeS001G027082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G027082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a789879a63167dc4 : q11EdgeS001G027082P07AtanPositive.lo = N3.frac (1132771740613868868440314435849936646519029981008121821444836144798701027323828591312778008925991966118583326595283710276593869103004788656738742308791650000966127) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G027082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_88dc9b19b1fb7d6c : q11EdgeS001G027082P07AtanPositive.hi = N3.frac (1132771740614570322614431697001211994899969278160180908620315880892484638577435919964981137611557354071293788524166958819255991209860652713801300526507146086313489) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G027082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P07AtanPositive_exact : atanP q11EdgeS001G027082P07AtanMagnitude = q11EdgeS001G027082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G027082P07AtanMagnitude q11EdgeS001G027082P07AtanReduced q11EdgeS001G027082P07AtanShifted q11EdgeS001G027082P07AtanPositive
    q11EdgeS001G027082P07AtanReduced_exact q11EdgeS001G027082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P07AtanMagnitude = N3.frac (49920934895680090763) (4635295985937500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4635295985937500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4635295985937499999 rfl
  have hInt7 : (1 : Int) * 4635295985937500000 < (49920934895680090763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45285638909742590762 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G027082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G027082P07AtanShifted.lo = N3.frac (3719869943562543799089504056248579000592040554424318605089848975168330247816864689986509430236999453833657751350622565920516608391069614070926723739) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dc2bbc3513ab8cc9
  have hBridge24 : q11EdgeS001G027082P07AtanShifted.hi = N3.frac (3719869943599320199492578598483729885697224995213003823020718672401601551952205852075244152073718148073982319995520918769905612889331823362526098789) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b9fab8bba7951405
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) - (3719869943599320199492578598483729885697224995213003823020718672401601551952205852075244152073718148073982319995520918769905612889331823362526098789 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (1132771740613868868440314435849936646519029981008121821444836144798701027323828591312778008925991966118583326595283710276593869103004788656738742308791650000966127 : Int) * 100000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082P07AtanShifted.hi) = N3.frac (1132771740613868868440314435849936646519029981008121821444836144798701027323828591312778008925991966118583326595283710276593869103004788656738742308791650000966127) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) - (3719869943562543799089504056248579000592040554424318605089848975168330247816864689986509430236999453833657751350622565920516608391069614070926723739 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (1132771740614570322614431697001211994899969278160180908620315880892484638577435919964981137611557354071293788524166958819255991209860652713801300526507146086313489 : Int) * 200000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082P07AtanShifted.lo) = N3.frac (1132771740614570322614431697001211994899969278160180908620315880892484638577435919964981137611557354071293788524166958819255991209860652713801300526507146086313489) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G027082P07AtanPositive.lo = N3.frac (1132771740613868868440314435849936646519029981008121821444836144798701027323828591312778008925991966118583326595283710276593869103004788656738742308791650000966127) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a789879a63167dc4
  have hBridge46 : q11EdgeS001G027082P07AtanPositive.hi = N3.frac (1132771740614570322614431697001211994899969278160180908620315880892484638577435919964981137611557354071293788524166958819255991209860652713801300526507146086313489) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_88dc9b19b1fb7d6c
  have hInt47 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (1132771740613868868440314435849936646519029981008121821444836144798701027323828591312778008925991966118583326595283710276593869103004788656738742308791650000966127 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (1132771740613868868440314435849936646519029981008121821444836144798701027323828591312778008925991966118583326595283710276593869103004788656738742308791650000966127 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082P07AtanShifted.hi) = q11EdgeS001G027082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (1132771740614570322614431697001211994899969278160180908620315880892484638577435919964981137611557354071293788524166958819255991209860652713801300526507146086313489 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (1132771740614570322614431697001211994899969278160180908620315880892484638577435919964981137611557354071293788524166958819255991209860652713801300526507146086313489 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082P07AtanShifted.lo) = q11EdgeS001G027082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G027082P07AtanValue_exact : atanI q11EdgeS001G027082P07AtanArgument = q11EdgeS001G027082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G027082P07AtanArgument q11EdgeS001G027082P07AtanMagnitude q11EdgeS001G027082P07AtanPositive q11EdgeS001G027082P07AtanValue
    q11EdgeS001G027082P07AtanMagnitude_exact q11EdgeS001G027082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P07AtanArgument = N3.frac (49920934895680090763) (4635295985937500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4635295985937500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4635295985937499999 rfl
  have hInt7 : (0 : Int) * 4635295985937500000 ≤ (49920934895680090763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49920934895680090763 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G027082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082P07AtanPositive.lo = N3.frac (1132771740613868868440314435849936646519029981008121821444836144798701027323828591312778008925991966118583326595283710276593869103004788656738742308791650000966127) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a789879a63167dc4
  have hBridge10 : q11EdgeS001G027082P07AtanPositive.hi = N3.frac (1132771740614570322614431697001211994899969278160180908620315880892484638577435919964981137611557354071293788524166958819255991209860652713801300526507146086313489) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_88dc9b19b1fb7d6c
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1625308043499 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) ≤ (1132771740613868868440314435849936646519029981008121821444836144798701027323828591312778008925991966118583326595283710276593869103004788656738742308791650000966127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 442521287954665866357683775691808550060167001290811380282994176113553304915398182539704432632513880520537065907129618750184402301338462541329928199138270408343552 rfl
  have hInt13 : (1132771740613868868440314435849936646519029981008121821444836144798701027323828591312778008925991966118583326595283710276593869103004788656738742308791650000966127 : Int) * 1099511627776 < ((1625308043499 : Int)+1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 323792338192925152660130027932116665756034363151979198779607868380666175191153627361501384521934469791256692552581517813391636955566906871892471800861729591656447 rfl
  have hBridge14 : (rdn q11EdgeS001G027082P07AtanPositive.lo) = N3.frac (1625308043499) 1099511627776 := root129_rdn_cert (1625308043499 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1625308043501 : Int)-1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) < (1132771740614570322614431697001211994899969278160180908620315880892484638577435919964981137611557354071293788524166958819255991209860652713801300526507146086313489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 447464682601014383677516048775936077749813567292431587399310335784719703115712562304497598247685636860040662448628140274174061836257828151238029058772085415870463 rfl
  have hInt17 : (1132771740614570322614431697001211994899969278160180908620315880892484638577435919964981137611557354071293788524166958819255991209860652713801300526507146086313489 : Int) * 1099511627776 ≤ (1625308043501 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 318848943546576635340297754847989138066387797150358991663291708709499776990839247596708218906762713451753096011082996289401977420647541261984370941227914584129536 rfl
  have hBridge18 : (rup q11EdgeS001G027082P07AtanPositive.hi) = N3.frac (1625308043501) 1099511627776 := root129_rup_cert (1625308043501 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G027082P07AtanValue.lo = N3.frac (1625308043499) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G027082P07AtanValue.hi = N3.frac (1625308043501) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1625308043499 : Int) * 1099511627776 = (1625308043499 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G027082P07AtanPositive.lo) = q11EdgeS001G027082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1625308043501 : Int) * 1099511627776 = (1625308043501 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G027082P07AtanPositive.hi) = q11EdgeS001G027082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G027082P07 : EV := ⟨⟨((-215763032199 : Rat) / 274877906944), ((-863052128793 : Rat) / 1099511627776)⟩, ⟨((542913203083 : Rat) / 2199023255552), ((542913203085 : Rat) / 2199023255552)⟩, ⟨((1625308043499 : Rat) / 1099511627776), ((1625308043501 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G027082P07AtU_exact : edge q11EdgeS001G027082P07U q11EdgeS001G027082Y = q11EdgeS001G027082P07 := by
  refine q11Edge082_exact q11EdgeS001G027082P07U q11EdgeS001G027082Y q11EdgeS001G027082P07LogArgument q11EdgeS001G027082P07AtanArgument q11EdgeS001G027082P07LogValue q11EdgeS001G027082P07AtanValue q11EdgeS001G027082P07
    q11EdgeS001G027082P07LogArgument_exact q11EdgeS001G027082P07AtanArgument_exact q11EdgeS001G027082P07LogValue_exact q11EdgeS001G027082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P07U = N3.frac (49920934895680090763) (39167387550439075625) := rfl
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
  have hInt17 : 0 < (39167387550439075625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39167387550439075624 rfl
  have hInt18 : (0 : Int) * 39167387550439075625 ≤ (49920934895680090763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49920934895680090763 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G027082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62667820080702521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62667820080702520 rfl
  have hInt22 : (0 : Int) * 62667820080702521 ≤ (7416473577500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7416473577500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G027082P07LogValue.lo = N3.frac (542913203083) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G027082P07LogValue.hi = N3.frac (542913203085) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (542913203083 : Int) * (2199023255552 : Int) = (542913203083 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P07LogValue.lo) = N3.frac (542913203083) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (542913203085 : Int) * (2199023255552 : Int) = (542913203085 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P07LogValue.hi) = N3.frac (542913203085) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G027082P07AtanValue.lo = N3.frac (1625308043499) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G027082P07AtanValue.hi = N3.frac (1625308043501) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((542913203083 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1656110052469 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1656110052469) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39167387550439075625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86129996082633410687921029120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49920934895680090763 : Int) * (-1656110052469 : Int) * (86129996082633410687921029120000 : Int) = (-82674562109386288154950612243847 : Int) * 39167387550439075625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P07LogValue.lo) - (1 : Rat))) = N3.frac (-82674562109386288154950612243847) (86129996082633410687921029120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7416473577500000 : Int) * (1625308043499 : Int) * (2153249902065835267198025728 : Int) = (376689192497142317114765625 : Int) * 62667820080702521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G027082Y * q11EdgeS001G027082P07AtanValue.lo) = N3.frac (376689192497142317114765625) (2153249902065835267198025728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86129996082633410687921029120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86129996082633410687921029120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-82674562109386288154950612243847 : Int) * 2153249902065835267198025728 + (376689192497142317114765625 : Int) * 86129996082633410687921029120000) * (86129996082633410687921029120000 : Int) = (-67606994409500595470359987243847 : Int) * 86129996082633410687921029120000 * 2153249902065835267198025728 := rfl
  have hBridge57 : ((q11EdgeS001G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P07AtanValue.lo)) = N3.frac (-67606994409500595470359987243847) (86129996082633410687921029120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((542913203085 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1656110052467 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1656110052467) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39167387550439075625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86129996082633410687921029120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (49920934895680090763 : Int) * (-1656110052467 : Int) * (86129996082633410687921029120000 : Int) = (-82674562109286446285159252062321 : Int) * 39167387550439075625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P07LogValue.hi) - (1 : Rat))) = N3.frac (-82674562109286446285159252062321) (86129996082633410687921029120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7416473577500000 : Int) * (1625308043501 : Int) * (2153249902065835267198025728 : Int) = (376689192497605846713359375 : Int) * 62667820080702521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G027082Y * q11EdgeS001G027082P07AtanValue.hi) = N3.frac (376689192497605846713359375) (2153249902065835267198025728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86129996082633410687921029120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2153249902065835267198025728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86129996082633410687921029120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-82674562109286446285159252062321 : Int) * 2153249902065835267198025728 + (376689192497605846713359375 : Int) * 86129996082633410687921029120000) * (86129996082633410687921029120000 : Int) = (-67606994409382212416624877062321 : Int) * 86129996082633410687921029120000 * 2153249902065835267198025728 := rfl
  have hBridge77 : ((q11EdgeS001G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P07AtanValue.hi)) = N3.frac (-67606994409382212416624877062321) (86129996082633410687921029120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86129996082633410687921029120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-863052128796 : Int) * 86129996082633410687921029120000 ≤ (-67606994409500595470359987243847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74974175027581050370295729225728 rfl
  have hInt80 : (-67606994409500595470359987243847 : Int) * 1099511627776 < ((-863052128796 : Int)+1) * 86129996082633410687921029120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11155821055052360317625299894271 rfl
  have hBridge81 : (rdn ((q11EdgeS001G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P07AtanValue.lo))) = N3.frac (-863052128796) 1099511627776 := root129_rdn_cert (-863052128796 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86129996082633410687921029120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-863052128793 : Int)-1) * 86129996082633410687921029120000 < (-67606994409382212416624877062321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32877726975698901406816774651903 rfl
  have hInt84 : (-67606994409382212416624877062321 : Int) * 1099511627776 ≤ (-863052128793 : Int) * 86129996082633410687921029120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53252269106934509281104254468096 rfl
  have hBridge85 : (rup ((q11EdgeS001G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P07AtanValue.hi))) = N3.frac (-863052128793) 1099511627776 := root129_rup_cert (-863052128793 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G027082P07.g.lo = N3.frac (-215763032199) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-863052128796 : Int) * 274877906944 = (-215763032199 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P07AtanValue.lo))) = q11EdgeS001G027082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G027082P07.g.hi = N3.frac (-863052128793) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-863052128793 : Int) * 1099511627776 = (-863052128793 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P07AtanValue.hi))) = q11EdgeS001G027082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G027082P07.l.lo = N3.frac (542913203083) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (542913203083 : Int) * 2199023255552 = (542913203083 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P07LogValue.lo) = q11EdgeS001G027082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G027082P07.l.hi = N3.frac (542913203085) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (542913203085 : Int) * 2199023255552 = (542913203085 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P07LogValue.hi) = q11EdgeS001G027082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G027082P07.a.lo = N3.frac (1625308043499) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1625308043499 : Int) * 1099511627776 = (1625308043499 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G027082P07AtanValue.lo = q11EdgeS001G027082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G027082P07.a.hi = N3.frac (1625308043501) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1625308043501 : Int) * 1099511627776 = (1625308043501 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G027082P07AtanValue.hi = q11EdgeS001G027082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G027082P07_exact : edge (q11EdgeS001G027082X - pinnedEdge 7) q11EdgeS001G027082Y = q11EdgeS001G027082P07 := by
  rw [q11EdgeS001G027082P07U_exact]
  exact q11EdgeS001G027082P07AtU_exact

end Li2Lean.P0.Q11Data
end
