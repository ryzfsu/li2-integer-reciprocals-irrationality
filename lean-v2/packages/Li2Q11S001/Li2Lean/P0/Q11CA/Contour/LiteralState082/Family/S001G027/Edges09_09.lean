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
def q11EdgeS001G027082F00U : Rat := ((908543517321148709229 : Rat) / 313339100403512605000)
def q11EdgeS001G027082F00LogArgument : Rat := ((826826424874428335841644780225452789774441 : Rat) / 98181391841682553141533422393886025000000)
def q11EdgeS001G027082F00AtanArgument : Rat := ((908543517321148709229 : Rat) / 37082367887500000000)
theorem q11EdgeS001G027082F00U_exact : q11EdgeS001G027082X + frequencyEdge 0 = q11EdgeS001G027082F00U := by
  have hBridge1 : q11EdgeS001G027082X = N3.frac (751873967119392406729) (313339100403512605000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751873967119392406729 : Int) * 2 + (1 : Int) * 313339100403512605000) * (313339100403512605000 : Int) = (908543517321148709229 : Int) * 313339100403512605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G027082X + frequencyEdge 0) = N3.frac (908543517321148709229) (313339100403512605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G027082F00U = N3.frac (908543517321148709229) (313339100403512605000) := rfl
  have hInt9 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (908543517321148709229 : Int) * 313339100403512605000 = (908543517321148709229 : Int) * 313339100403512605000 := rfl
  have hBridge12 : (q11EdgeS001G027082X + frequencyEdge 0) = q11EdgeS001G027082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G027082F00LogArgument_exact : q11EdgeS001G027082F00U ^ 2 + q11EdgeS001G027082Y ^ 2 = q11EdgeS001G027082F00LogArgument := by
  have hBridge1 : q11EdgeS001G027082F00U = N3.frac (908543517321148709229) (313339100403512605000) := rfl
  have hInt2 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (908543517321148709229 : Int) * (908543517321148709229 : Int) * (98181391841682553141533422393886025000000 : Int) = (825451322866284444628988530225452789774441 : Int) * 313339100403512605000 * 313339100403512605000 := rfl
  have hBridge6 : (q11EdgeS001G027082F00U * q11EdgeS001G027082F00U) = N3.frac (825451322866284444628988530225452789774441) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F00U ^ 2) = (q11EdgeS001G027082F00U * q11EdgeS001G027082F00U) := pow_two q11EdgeS001G027082F00U
  have hBridge8 : (q11EdgeS001G027082F00U ^ 2) = N3.frac (825451322866284444628988530225452789774441) (98181391841682553141533422393886025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((825451322866284444628988530225452789774441 : Int) * 3927255673667302125661336895755441 + (55004080325755648506250000000000 : Int) * 98181391841682553141533422393886025000000) * (98181391841682553141533422393886025000000 : Int) = (826826424874428335841644780225452789774441 : Int) * 98181391841682553141533422393886025000000 * 3927255673667302125661336895755441 := rfl
  have hBridge21 : ((q11EdgeS001G027082F00U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = N3.frac (826826424874428335841644780225452789774441) (98181391841682553141533422393886025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G027082F00LogArgument = N3.frac (826826424874428335841644780225452789774441) (98181391841682553141533422393886025000000) := rfl
  have hInt23 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (826826424874428335841644780225452789774441 : Int) * 98181391841682553141533422393886025000000 = (826826424874428335841644780225452789774441 : Int) * 98181391841682553141533422393886025000000 := rfl
  have hBridge26 : ((q11EdgeS001G027082F00U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = q11EdgeS001G027082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G027082F00AtanArgument_exact : q11EdgeS001G027082F00U / q11EdgeS001G027082Y = q11EdgeS001G027082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G027082F00U = N3.frac (908543517321148709229) (313339100403512605000) := rfl
  have hBridge2 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7416473577500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (908543517321148709229 : Int) * 62667820080702521 * (37082367887500000000 : Int) = (908543517321148709229 : Int) * 313339100403512605000 * (7416473577500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G027082F00U / q11EdgeS001G027082Y) = N3.frac (908543517321148709229) (37082367887500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G027082F00AtanArgument = N3.frac (908543517321148709229) (37082367887500000000) := rfl
  have hInt10 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (908543517321148709229 : Int) * 37082367887500000000 = (908543517321148709229 : Int) * 37082367887500000000 := rfl
  have hBridge13 : (q11EdgeS001G027082F00U / q11EdgeS001G027082Y) = q11EdgeS001G027082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G027082F00LogK : Int := 3
def q11EdgeS001G027082F00LogDown : Rat := ((1157430714783 : Rat) / 1099511627776)
def q11EdgeS001G027082F00LogUp : Rat := ((36169709837 : Rat) / 34359738368)
def q11EdgeS001G027082F00LogY : Rat := ((57919087007 : Rat) / 2256942342559)
theorem q11EdgeS001G027082F00LogK_exact : logRed q11EdgeS001G027082F00LogArgument = q11EdgeS001G027082F00LogK := by
  have hBridge1 : q11EdgeS001G027082F00LogArgument = N3.frac (826826424874428335841644780225452789774441) (98181391841682553141533422393886025000000) := rfl
  have hInt2 : (98181391841682553141533422393886025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-30578658465690864027047393731249393284839 : Int) * 826826424874428335841644780225452789774441 + (257515628800746338015503840506634808149635 : Int) * 98181391841682553141533422393886025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G027082F00LogArgument.num = (826826424874428335841644780225452789774441 : Int) ∧ q11EdgeS001G027082F00LogArgument.den = (98181391841682553141533422393886025000000 : Nat) := N3.canonical hInt2 (-30578658465690864027047393731249393284839) (257515628800746338015503840506634808149635) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 826826424874428335841644780225452789774441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (826826424874428335841644780225452789774441 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 826826424874428335841644780225452789774441 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98181391841682553141533422393886025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98181391841682553141533422393886025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98181391841682553141533422393886025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (785451134733460425132267379151088200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (826826424874428335841644780225452789774441 : Int) * 1 * (785451134733460425132267379151088200000000 : Int) = (826826424874428335841644780225452789774441 : Int) * 98181391841682553141533422393886025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G027082F00LogArgument / pow2z (3 : Int)) = N3.frac (826826424874428335841644780225452789774441) (785451134733460425132267379151088200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (785451134733460425132267379151088200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 785451134733460425132267379151088199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (826826424874428335841644780225452789774441 : Int) * 3 ≤ (4 : Int) * 785451134733460425132267379151088200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 661325264310556693004135175927994430676677 rfl
  have hBridge42 : (q11EdgeS001G027082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (785451134733460425132267379151088200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 785451134733460425132267379151088199999999 rfl
  have hInt45 : (2 : Int) * 785451134733460425132267379151088200000000 ≤ (826826424874428335841644780225452789774441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 909577005156364157260399582374181969323323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G027082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G027082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G027082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 826826424874428335841644780225452789774441 : Int) - (Nat.log2 98181391841682553141533422393886025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G027082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G027082F00LogDown_exact : rdn (q11EdgeS001G027082F00LogArgument / pow2z q11EdgeS001G027082F00LogK) = q11EdgeS001G027082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G027082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G027082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F00LogArgument = N3.frac (826826424874428335841644780225452789774441) (98181391841682553141533422393886025000000) := rfl
  have hInt10 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (785451134733460425132267379151088200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (826826424874428335841644780225452789774441 : Int) * 1 * (785451134733460425132267379151088200000000 : Int) = (826826424874428335841644780225452789774441 : Int) * 98181391841682553141533422393886025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F00LogArgument / pow2z q11EdgeS001G027082F00LogK) = N3.frac (826826424874428335841644780225452789774441) (785451134733460425132267379151088200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (785451134733460425132267379151088200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1157430714783 : Int) * 785451134733460425132267379151088200000000 ≤ (826826424874428335841644780225452789774441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 225737890822365306543286073259091190473216 rfl
  have hInt18 : (826826424874428335841644780225452789774441 : Int) * 1099511627776 < ((1157430714783 : Int)+1) * 785451134733460425132267379151088200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 559713243911095118588981305891997009526783 rfl
  have hBridge19 : (rdn (q11EdgeS001G027082F00LogArgument / pow2z q11EdgeS001G027082F00LogK)) = N3.frac (1157430714783) 1099511627776 := root129_rdn_cert (1157430714783 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082F00LogDown = N3.frac (1157430714783) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1157430714783 : Int) * 1099511627776 = (1157430714783 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G027082F00LogArgument / pow2z q11EdgeS001G027082F00LogK)) = q11EdgeS001G027082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082F00LogUp_exact : rup (q11EdgeS001G027082F00LogArgument / pow2z q11EdgeS001G027082F00LogK) = q11EdgeS001G027082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G027082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G027082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F00LogArgument = N3.frac (826826424874428335841644780225452789774441) (98181391841682553141533422393886025000000) := rfl
  have hInt10 : (98181391841682553141533422393886025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (785451134733460425132267379151088200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (826826424874428335841644780225452789774441 : Int) * 1 * (785451134733460425132267379151088200000000 : Int) = (826826424874428335841644780225452789774441 : Int) * 98181391841682553141533422393886025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F00LogArgument / pow2z q11EdgeS001G027082F00LogK) = N3.frac (826826424874428335841644780225452789774441) (785451134733460425132267379151088200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (785451134733460425132267379151088200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1157430714784 : Int)-1) * 785451134733460425132267379151088200000000 < (826826424874428335841644780225452789774441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225737890822365306543286073259091190473215 rfl
  have hInt18 : (826826424874428335841644780225452789774441 : Int) * 1099511627776 ≤ (1157430714784 : Int) * 785451134733460425132267379151088200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 559713243911095118588981305891997009526784 rfl
  have hBridge19 : (rup (q11EdgeS001G027082F00LogArgument / pow2z q11EdgeS001G027082F00LogK)) = N3.frac (1157430714784) 1099511627776 := root129_rup_cert (1157430714784 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082F00LogUp = N3.frac (36169709837) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1157430714784 : Int) * 34359738368 = (36169709837 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G027082F00LogArgument / pow2z q11EdgeS001G027082F00LogK)) = q11EdgeS001G027082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082F00LogY_exact : logCoordinate q11EdgeS001G027082F00LogDown = q11EdgeS001G027082F00LogY := by
  have hBridge1 : q11EdgeS001G027082F00LogDown = N3.frac (1157430714783) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1157430714783 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (57919087007 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G027082F00LogDown - (1 : Rat)) = N3.frac (57919087007) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1157430714783 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2256942342559 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G027082F00LogDown + (1 : Rat)) = N3.frac (2256942342559) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57919087007 : Int) * 1099511627776 * (2256942342559 : Int) = (57919087007 : Int) * 1099511627776 * (2256942342559 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G027082F00LogDown - (1 : Rat)) / (q11EdgeS001G027082F00LogDown + (1 : Rat))) = N3.frac (57919087007) (2256942342559) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G027082F00LogDown = ((q11EdgeS001G027082F00LogDown - (1 : Rat)) / (q11EdgeS001G027082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G027082F00LogDown = N3.frac (57919087007) (2256942342559) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G027082F00LogY = N3.frac (57919087007) (2256942342559) := rfl
  have hInt23 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57919087007 : Int) * 2256942342559 = (57919087007 : Int) * 2256942342559 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G027082F00LogDown = q11EdgeS001G027082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G027082F00LogH0 : Rat := ((11885111169148438491732892207634927933775126848907537988737956544938195991616497529345236665813624111409504846584833642207997548 : Rat) / 11882501648309385575276713669944756190142901477045186524839434112103351437926292245136245627379714363917487327883601300903579465)
def q11EdgeS001G027082F00LogH1 : Rat := ((777888506423568166844889767132528470836008182555097234487681877260649173203141110748158171226251351267 : Rat) / 2332743319430376579840155580232441351960496275258238290009216334622836672179460337591678902498301872265)
def q11EdgeS001G027082F00LogH2 : Rat := ((91634786698630934679652774413952018036359128045792634611337655359231004417888 : Rat) / 457958395917519861131170713948649468683791544507080227123725212662075564741065)
def q11EdgeS001G027082F00LogH3 : Rat := ((2570038150752181658402349273561491728736776338216815 : Rat) / 17981051806639404540332948453271865910456237057221173)
def q11EdgeS001G027082F00LogH4 : Rat := ((56061867699750291455315732 : Rat) / 504285085025934943764179619)
def q11EdgeS001G027082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082F00LogP1 : Rat := ((3354620639724436218049 : Rat) / 5093788737635706502668481)
def q11EdgeS001G027082F00LogP2 : Rat := ((11253479636465185698937367260643138273366401 : Rat) / 25946683703664364416064860682931985440773790847361)
def q11EdgeS001G027082F00LogP3 : Rat := ((37751155057204757178355207099469031121991019137930358444106371649 : Rat) / 132166925228721460643916511962092198754340994085737439285346381720656728641)
def q11EdgeS001G027082F00LogP4 : Rat := ((126640803928336608076116576348697168536649899434758621240492611401531235541865195692801 : Rat) / 673230395218001898943767844222926797102596327635855206351866186038336701927694181123139654400664321)
def q11EdgeS001G027082F00LogP5 : Rat := ((424831854689293447439923864767457424826795318804201113591433015121243507253364439670335171894913040855565249 : Rat) / 3429293404995493672518532083678140314615555981831222662291322976076003300988828930775251263313048878475465318292525627966401)
def q11EdgeS001G027082F00LogP6 : Rat := ((1425149708153116313227284380372893218602395152380306175191737313974694542017633227099400557992169662228106522485710023239710979201 : Rat) / 17468096124414449321943437244597534834483018264343540115768319179684127861136389389385051906716878163554196942394018492665321239362916977547909706881)
theorem q11EdgeS001G027082F00LogH6_exact : hsum (q11EdgeS001G027082F00LogY ^ 2) 6 0 = q11EdgeS001G027082F00LogH6 := by
  have hBridge1 : q11EdgeS001G027082F00LogY = N3.frac (57919087007) (2256942342559) := rfl
  have hInt2 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57919087007 : Int) * (57919087007 : Int) * (5093788737635706502668481 : Int) = (3354620639724436218049 : Int) * 2256942342559 * 2256942342559 := rfl
  have hBridge6 : (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) = N3.frac (3354620639724436218049) (5093788737635706502668481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F00LogY ^ 2) = (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) := pow_two q11EdgeS001G027082F00LogY
  have hBridge8 : (q11EdgeS001G027082F00LogY ^ 2) = N3.frac (3354620639724436218049) (5093788737635706502668481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G027082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G027082F00LogH5_exact : hsum (q11EdgeS001G027082F00LogY ^ 2) 5 1 = q11EdgeS001G027082F00LogH5 := by
  have hBridge1 : q11EdgeS001G027082F00LogY = N3.frac (57919087007) (2256942342559) := rfl
  have hInt2 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57919087007 : Int) * (57919087007 : Int) * (5093788737635706502668481 : Int) = (3354620639724436218049 : Int) * 2256942342559 * 2256942342559 := rfl
  have hBridge6 : (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) = N3.frac (3354620639724436218049) (5093788737635706502668481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F00LogY ^ 2) = (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) := pow_two q11EdgeS001G027082F00LogY
  have hBridge8 : (q11EdgeS001G027082F00LogY ^ 2) = N3.frac (3354620639724436218049) (5093788737635706502668481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3354620639724436218049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5093788737635706502668481 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G027082F00LogY ^ 2) * q11EdgeS001G027082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082F00LogY ^ 2) * q11EdgeS001G027082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082F00LogY ^ 2) * q11EdgeS001G027082F00LogH6)) = q11EdgeS001G027082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F00LogY ^ 2) 5 0 q11EdgeS001G027082F00LogH6 q11EdgeS001G027082F00LogH5 q11EdgeS001G027082F00LogH6_exact hBridge32
theorem q11EdgeS001G027082F00LogH4_exact : hsum (q11EdgeS001G027082F00LogY ^ 2) 4 2 = q11EdgeS001G027082F00LogH4 := by
  have hBridge1 : q11EdgeS001G027082F00LogY = N3.frac (57919087007) (2256942342559) := rfl
  have hInt2 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57919087007 : Int) * (57919087007 : Int) * (5093788737635706502668481 : Int) = (3354620639724436218049 : Int) * 2256942342559 * 2256942342559 := rfl
  have hBridge6 : (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) = N3.frac (3354620639724436218049) (5093788737635706502668481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F00LogY ^ 2) = (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) := pow_two q11EdgeS001G027082F00LogY
  have hBridge8 : (q11EdgeS001G027082F00LogY ^ 2) = N3.frac (3354620639724436218049) (5093788737635706502668481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F00LogH4 = N3.frac (56061867699750291455315732) (504285085025934943764179619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56031676113992771529353291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3354620639724436218049 : Int) * (1 : Int) * (56031676113992771529353291 : Int) = (3354620639724436218049 : Int) * 5093788737635706502668481 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G027082F00LogY ^ 2) * q11EdgeS001G027082F00LogH5) = N3.frac (3354620639724436218049) (56031676113992771529353291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56031676113992771529353291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (504285085025934943764179619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56031676113992771529353291 + (3354620639724436218049 : Int) * 9) * (504285085025934943764179619 : Int) = (56061867699750291455315732 : Int) * 9 * 56031676113992771529353291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082F00LogY ^ 2) * q11EdgeS001G027082F00LogH5)) = N3.frac (56061867699750291455315732) (504285085025934943764179619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (504285085025934943764179619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (504285085025934943764179619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56061867699750291455315732 : Int) * 504285085025934943764179619 = (56061867699750291455315732 : Int) * 504285085025934943764179619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082F00LogY ^ 2) * q11EdgeS001G027082F00LogH5)) = q11EdgeS001G027082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F00LogY ^ 2) 4 1 q11EdgeS001G027082F00LogH5 q11EdgeS001G027082F00LogH4 q11EdgeS001G027082F00LogH5_exact hBridge32
theorem q11EdgeS001G027082F00LogH3_exact : hsum (q11EdgeS001G027082F00LogY ^ 2) 3 3 = q11EdgeS001G027082F00LogH3 := by
  have hBridge1 : q11EdgeS001G027082F00LogY = N3.frac (57919087007) (2256942342559) := rfl
  have hInt2 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57919087007 : Int) * (57919087007 : Int) * (5093788737635706502668481 : Int) = (3354620639724436218049 : Int) * 2256942342559 * 2256942342559 := rfl
  have hBridge6 : (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) = N3.frac (3354620639724436218049) (5093788737635706502668481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F00LogY ^ 2) = (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) := pow_two q11EdgeS001G027082F00LogY
  have hBridge8 : (q11EdgeS001G027082F00LogY ^ 2) = N3.frac (3354620639724436218049) (5093788737635706502668481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F00LogH3 = N3.frac (2570038150752181658402349273561491728736776338216815) (17981051806639404540332948453271865910456237057221173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F00LogH4 = N3.frac (56061867699750291455315732) (504285085025934943764179619) := rfl
  have hInt19 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (504285085025934943764179619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2568721686662772077190421207610266558636605293888739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3354620639724436218049 : Int) * (56061867699750291455315732 : Int) * (2568721686662772077190421207610266558636605293888739 : Int) = (188066298487083030275437993032167157167292046868 : Int) * 5093788737635706502668481 * 504285085025934943764179619 := rfl
  have hBridge23 : ((q11EdgeS001G027082F00LogY ^ 2) * q11EdgeS001G027082F00LogH4) = N3.frac (188066298487083030275437993032167157167292046868) (2568721686662772077190421207610266558636605293888739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2568721686662772077190421207610266558636605293888739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17981051806639404540332948453271865910456237057221173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2568721686662772077190421207610266558636605293888739 + (188066298487083030275437993032167157167292046868 : Int) * 7) * (17981051806639404540332948453271865910456237057221173 : Int) = (2570038150752181658402349273561491728736776338216815 : Int) * 7 * 2568721686662772077190421207610266558636605293888739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082F00LogY ^ 2) * q11EdgeS001G027082F00LogH4)) = N3.frac (2570038150752181658402349273561491728736776338216815) (17981051806639404540332948453271865910456237057221173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17981051806639404540332948453271865910456237057221173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17981051806639404540332948453271865910456237057221173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2570038150752181658402349273561491728736776338216815 : Int) * 17981051806639404540332948453271865910456237057221173 = (2570038150752181658402349273561491728736776338216815 : Int) * 17981051806639404540332948453271865910456237057221173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082F00LogY ^ 2) * q11EdgeS001G027082F00LogH4)) = q11EdgeS001G027082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F00LogY ^ 2) 3 2 q11EdgeS001G027082F00LogH4 q11EdgeS001G027082F00LogH3 q11EdgeS001G027082F00LogH4_exact hBridge32
theorem q11EdgeS001G027082F00LogH2_exact : hsum (q11EdgeS001G027082F00LogY ^ 2) 2 4 = q11EdgeS001G027082F00LogH2 := by
  have hBridge1 : q11EdgeS001G027082F00LogY = N3.frac (57919087007) (2256942342559) := rfl
  have hInt2 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57919087007 : Int) * (57919087007 : Int) * (5093788737635706502668481 : Int) = (3354620639724436218049 : Int) * 2256942342559 * 2256942342559 := rfl
  have hBridge6 : (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) = N3.frac (3354620639724436218049) (5093788737635706502668481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F00LogY ^ 2) = (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) := pow_two q11EdgeS001G027082F00LogY
  have hBridge8 : (q11EdgeS001G027082F00LogY ^ 2) = N3.frac (3354620639724436218049) (5093788737635706502668481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F00LogH2 = N3.frac (91634786698630934679652774413952018036359128045792634611337655359231004417888) (457958395917519861131170713948649468683791544507080227123725212662075564741065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F00LogH3 = N3.frac (2570038150752181658402349273561491728736776338216815) (17981051806639404540332948453271865910456237057221173) := rfl
  have hInt19 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17981051806639404540332948453271865910456237057221173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91591679183503972226234142789729893736758308901416045424745042532415112948213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3354620639724436218049 : Int) * (2570038150752181658402349273561491728736776338216815 : Int) * (91591679183503972226234142789729893736758308901416045424745042532415112948213 : Int) = (8621503025392490683726324844424859920163828875317837318522565363178293935 : Int) * 5093788737635706502668481 * 17981051806639404540332948453271865910456237057221173 := rfl
  have hBridge23 : ((q11EdgeS001G027082F00LogY ^ 2) * q11EdgeS001G027082F00LogH3) = N3.frac (8621503025392490683726324844424859920163828875317837318522565363178293935) (91591679183503972226234142789729893736758308901416045424745042532415112948213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91591679183503972226234142789729893736758308901416045424745042532415112948213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (457958395917519861131170713948649468683791544507080227123725212662075564741065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 91591679183503972226234142789729893736758308901416045424745042532415112948213 + (8621503025392490683726324844424859920163828875317837318522565363178293935 : Int) * 5) * (457958395917519861131170713948649468683791544507080227123725212662075564741065 : Int) = (91634786698630934679652774413952018036359128045792634611337655359231004417888 : Int) * 5 * 91591679183503972226234142789729893736758308901416045424745042532415112948213 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082F00LogY ^ 2) * q11EdgeS001G027082F00LogH3)) = N3.frac (91634786698630934679652774413952018036359128045792634611337655359231004417888) (457958395917519861131170713948649468683791544507080227123725212662075564741065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (457958395917519861131170713948649468683791544507080227123725212662075564741065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (457958395917519861131170713948649468683791544507080227123725212662075564741065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91634786698630934679652774413952018036359128045792634611337655359231004417888 : Int) * 457958395917519861131170713948649468683791544507080227123725212662075564741065 = (91634786698630934679652774413952018036359128045792634611337655359231004417888 : Int) * 457958395917519861131170713948649468683791544507080227123725212662075564741065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082F00LogY ^ 2) * q11EdgeS001G027082F00LogH3)) = q11EdgeS001G027082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F00LogY ^ 2) 2 3 q11EdgeS001G027082F00LogH3 q11EdgeS001G027082F00LogH2 q11EdgeS001G027082F00LogH3_exact hBridge32
theorem q11EdgeS001G027082F00LogH1_exact : hsum (q11EdgeS001G027082F00LogY ^ 2) 1 5 = q11EdgeS001G027082F00LogH1 := by
  have hBridge1 : q11EdgeS001G027082F00LogY = N3.frac (57919087007) (2256942342559) := rfl
  have hInt2 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57919087007 : Int) * (57919087007 : Int) * (5093788737635706502668481 : Int) = (3354620639724436218049 : Int) * 2256942342559 * 2256942342559 := rfl
  have hBridge6 : (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) = N3.frac (3354620639724436218049) (5093788737635706502668481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F00LogY ^ 2) = (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) := pow_two q11EdgeS001G027082F00LogY
  have hBridge8 : (q11EdgeS001G027082F00LogY ^ 2) = N3.frac (3354620639724436218049) (5093788737635706502668481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F00LogH1 = N3.frac (777888506423568166844889767132528470836008182555097234487681877260649173203141110748158171226251351267) (2332743319430376579840155580232441351960496275258238290009216334622836672179460337591678902498301872265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F00LogH2 = N3.frac (91634786698630934679652774413952018036359128045792634611337655359231004417888) (457958395917519861131170713948649468683791544507080227123725212662075564741065) := rfl
  have hInt19 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (457958395917519861131170713948649468683791544507080227123725212662075564741065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2332743319430376579840155580232441351960496275258238290009216334622836672179460337591678902498301872265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3354620639724436218049 : Int) * (91634786698630934679652774413952018036359128045792634611337655359231004417888 : Int) * (2332743319430376579840155580232441351960496275258238290009216334622836672179460337591678902498301872265 : Int) = (307399946775973564837907055048020182509424135684471151276432386370282476654331550931870393484060512 : Int) * 5093788737635706502668481 * 457958395917519861131170713948649468683791544507080227123725212662075564741065 := rfl
  have hBridge23 : ((q11EdgeS001G027082F00LogY ^ 2) * q11EdgeS001G027082F00LogH2) = N3.frac (307399946775973564837907055048020182509424135684471151276432386370282476654331550931870393484060512) (2332743319430376579840155580232441351960496275258238290009216334622836672179460337591678902498301872265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2332743319430376579840155580232441351960496275258238290009216334622836672179460337591678902498301872265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2332743319430376579840155580232441351960496275258238290009216334622836672179460337591678902498301872265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2332743319430376579840155580232441351960496275258238290009216334622836672179460337591678902498301872265 + (307399946775973564837907055048020182509424135684471151276432386370282476654331550931870393484060512 : Int) * 3) * (2332743319430376579840155580232441351960496275258238290009216334622836672179460337591678902498301872265 : Int) = (777888506423568166844889767132528470836008182555097234487681877260649173203141110748158171226251351267 : Int) * 3 * 2332743319430376579840155580232441351960496275258238290009216334622836672179460337591678902498301872265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082F00LogY ^ 2) * q11EdgeS001G027082F00LogH2)) = N3.frac (777888506423568166844889767132528470836008182555097234487681877260649173203141110748158171226251351267) (2332743319430376579840155580232441351960496275258238290009216334622836672179460337591678902498301872265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2332743319430376579840155580232441351960496275258238290009216334622836672179460337591678902498301872265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2332743319430376579840155580232441351960496275258238290009216334622836672179460337591678902498301872265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (777888506423568166844889767132528470836008182555097234487681877260649173203141110748158171226251351267 : Int) * 2332743319430376579840155580232441351960496275258238290009216334622836672179460337591678902498301872265 = (777888506423568166844889767132528470836008182555097234487681877260649173203141110748158171226251351267 : Int) * 2332743319430376579840155580232441351960496275258238290009216334622836672179460337591678902498301872265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082F00LogY ^ 2) * q11EdgeS001G027082F00LogH2)) = q11EdgeS001G027082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F00LogY ^ 2) 1 4 q11EdgeS001G027082F00LogH2 q11EdgeS001G027082F00LogH1 q11EdgeS001G027082F00LogH2_exact hBridge32
theorem q11EdgeS001G027082F00LogH0_exact : hsum (q11EdgeS001G027082F00LogY ^ 2) 0 6 = q11EdgeS001G027082F00LogH0 := by
  have hBridge1 : q11EdgeS001G027082F00LogY = N3.frac (57919087007) (2256942342559) := rfl
  have hInt2 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57919087007 : Int) * (57919087007 : Int) * (5093788737635706502668481 : Int) = (3354620639724436218049 : Int) * 2256942342559 * 2256942342559 := rfl
  have hBridge6 : (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) = N3.frac (3354620639724436218049) (5093788737635706502668481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F00LogY ^ 2) = (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) := pow_two q11EdgeS001G027082F00LogY
  have hBridge8 : (q11EdgeS001G027082F00LogY ^ 2) = N3.frac (3354620639724436218049) (5093788737635706502668481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082F00LogH0 = N3.frac (11885111169148438491732892207634927933775126848907537988737956544938195991616497529345236665813624111409504846584833642207997548) (11882501648309385575276713669944756190142901477045186524839434112103351437926292245136245627379714363917487327883601300903579465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082F00LogH1 = N3.frac (777888506423568166844889767132528470836008182555097234487681877260649173203141110748158171226251351267) (2332743319430376579840155580232441351960496275258238290009216334622836672179460337591678902498301872265) := rfl
  have hInt19 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2332743319430376579840155580232441351960496275258238290009216334622836672179460337591678902498301872265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11882501648309385575276713669944756190142901477045186524839434112103351437926292245136245627379714363917487327883601300903579465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3354620639724436218049 : Int) * (777888506423568166844889767132528470836008182555097234487681877260649173203141110748158171226251351267 : Int) * (11882501648309385575276713669944756190142901477045186524839434112103351437926292245136245627379714363917487327883601300903579465 : Int) = (2609520839052916456178537690171743632225371862351463898522432834844553690205284208991038433909747492017518701232341304418083 : Int) * 5093788737635706502668481 * 2332743319430376579840155580232441351960496275258238290009216334622836672179460337591678902498301872265 := rfl
  have hBridge23 : ((q11EdgeS001G027082F00LogY ^ 2) * q11EdgeS001G027082F00LogH1) = N3.frac (2609520839052916456178537690171743632225371862351463898522432834844553690205284208991038433909747492017518701232341304418083) (11882501648309385575276713669944756190142901477045186524839434112103351437926292245136245627379714363917487327883601300903579465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11882501648309385575276713669944756190142901477045186524839434112103351437926292245136245627379714363917487327883601300903579465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11882501648309385575276713669944756190142901477045186524839434112103351437926292245136245627379714363917487327883601300903579465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11882501648309385575276713669944756190142901477045186524839434112103351437926292245136245627379714363917487327883601300903579465 + (2609520839052916456178537690171743632225371862351463898522432834844553690205284208991038433909747492017518701232341304418083 : Int) * 1) * (11882501648309385575276713669944756190142901477045186524839434112103351437926292245136245627379714363917487327883601300903579465 : Int) = (11885111169148438491732892207634927933775126848907537988737956544938195991616497529345236665813624111409504846584833642207997548 : Int) * 1 * 11882501648309385575276713669944756190142901477045186524839434112103351437926292245136245627379714363917487327883601300903579465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082F00LogY ^ 2) * q11EdgeS001G027082F00LogH1)) = N3.frac (11885111169148438491732892207634927933775126848907537988737956544938195991616497529345236665813624111409504846584833642207997548) (11882501648309385575276713669944756190142901477045186524839434112103351437926292245136245627379714363917487327883601300903579465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11882501648309385575276713669944756190142901477045186524839434112103351437926292245136245627379714363917487327883601300903579465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11882501648309385575276713669944756190142901477045186524839434112103351437926292245136245627379714363917487327883601300903579465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11885111169148438491732892207634927933775126848907537988737956544938195991616497529345236665813624111409504846584833642207997548 : Int) * 11882501648309385575276713669944756190142901477045186524839434112103351437926292245136245627379714363917487327883601300903579465 = (11885111169148438491732892207634927933775126848907537988737956544938195991616497529345236665813624111409504846584833642207997548 : Int) * 11882501648309385575276713669944756190142901477045186524839434112103351437926292245136245627379714363917487327883601300903579465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082F00LogY ^ 2) * q11EdgeS001G027082F00LogH1)) = q11EdgeS001G027082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082F00LogY ^ 2) 0 5 q11EdgeS001G027082F00LogH1 q11EdgeS001G027082F00LogH0 q11EdgeS001G027082F00LogH1_exact hBridge32
theorem q11EdgeS001G027082F00LogP0_exact : (q11EdgeS001G027082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G027082F00LogP0 := by
  have hBridge1 : q11EdgeS001G027082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G027082F00LogP1_exact : (q11EdgeS001G027082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G027082F00LogP1 := by
  have hBridge1 : q11EdgeS001G027082F00LogP1 = N3.frac (3354620639724436218049) (5093788737635706502668481) := rfl
  have hBridge2 : q11EdgeS001G027082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082F00LogY = N3.frac (57919087007) (2256942342559) := rfl
  have hInt4 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57919087007 : Int) * (57919087007 : Int) * (5093788737635706502668481 : Int) = (3354620639724436218049 : Int) * 2256942342559 * 2256942342559 := rfl
  have hBridge8 : (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) = N3.frac (3354620639724436218049) (5093788737635706502668481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F00LogY ^ 2) = (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) := pow_two q11EdgeS001G027082F00LogY
  have hBridge10 : (q11EdgeS001G027082F00LogY ^ 2) = N3.frac (3354620639724436218049) (5093788737635706502668481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3354620639724436218049 : Int) * (5093788737635706502668481 : Int) = (3354620639724436218049 : Int) * 1 * 5093788737635706502668481 := rfl
  have hBridge15 : (q11EdgeS001G027082F00LogP0 * (q11EdgeS001G027082F00LogY ^ 2)) = N3.frac (3354620639724436218049) (5093788737635706502668481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3354620639724436218049 : Int) * 5093788737635706502668481 = (3354620639724436218049 : Int) * 5093788737635706502668481 := rfl
  have hBridge19 : (q11EdgeS001G027082F00LogP0 * (q11EdgeS001G027082F00LogY ^ 2)) = q11EdgeS001G027082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F00LogY ^ 2) 0 q11EdgeS001G027082F00LogP0 q11EdgeS001G027082F00LogP1 q11EdgeS001G027082F00LogP0_exact hBridge19
theorem q11EdgeS001G027082F00LogP2_exact : (q11EdgeS001G027082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G027082F00LogP2 := by
  have hBridge1 : q11EdgeS001G027082F00LogP2 = N3.frac (11253479636465185698937367260643138273366401) (25946683703664364416064860682931985440773790847361) := rfl
  have hBridge2 : q11EdgeS001G027082F00LogP1 = N3.frac (3354620639724436218049) (5093788737635706502668481) := rfl
  have hBridge3 : q11EdgeS001G027082F00LogY = N3.frac (57919087007) (2256942342559) := rfl
  have hInt4 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57919087007 : Int) * (57919087007 : Int) * (5093788737635706502668481 : Int) = (3354620639724436218049 : Int) * 2256942342559 * 2256942342559 := rfl
  have hBridge8 : (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) = N3.frac (3354620639724436218049) (5093788737635706502668481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F00LogY ^ 2) = (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) := pow_two q11EdgeS001G027082F00LogY
  have hBridge10 : (q11EdgeS001G027082F00LogY ^ 2) = N3.frac (3354620639724436218049) (5093788737635706502668481) := hBridge9.trans hBridge8
  have hInt11 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25946683703664364416064860682931985440773790847361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3354620639724436218049 : Int) * (3354620639724436218049 : Int) * (25946683703664364416064860682931985440773790847361 : Int) = (11253479636465185698937367260643138273366401 : Int) * 5093788737635706502668481 * 5093788737635706502668481 := rfl
  have hBridge15 : (q11EdgeS001G027082F00LogP1 * (q11EdgeS001G027082F00LogY ^ 2)) = N3.frac (11253479636465185698937367260643138273366401) (25946683703664364416064860682931985440773790847361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25946683703664364416064860682931985440773790847361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25946683703664364416064860682931985440773790847361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11253479636465185698937367260643138273366401 : Int) * 25946683703664364416064860682931985440773790847361 = (11253479636465185698937367260643138273366401 : Int) * 25946683703664364416064860682931985440773790847361 := rfl
  have hBridge19 : (q11EdgeS001G027082F00LogP1 * (q11EdgeS001G027082F00LogY ^ 2)) = q11EdgeS001G027082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F00LogY ^ 2) 1 q11EdgeS001G027082F00LogP1 q11EdgeS001G027082F00LogP2 q11EdgeS001G027082F00LogP1_exact hBridge19
theorem q11EdgeS001G027082F00LogP3_exact : (q11EdgeS001G027082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G027082F00LogP3 := by
  have hBridge1 : q11EdgeS001G027082F00LogP3 = N3.frac (37751155057204757178355207099469031121991019137930358444106371649) (132166925228721460643916511962092198754340994085737439285346381720656728641) := rfl
  have hBridge2 : q11EdgeS001G027082F00LogP2 = N3.frac (11253479636465185698937367260643138273366401) (25946683703664364416064860682931985440773790847361) := rfl
  have hBridge3 : q11EdgeS001G027082F00LogY = N3.frac (57919087007) (2256942342559) := rfl
  have hInt4 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57919087007 : Int) * (57919087007 : Int) * (5093788737635706502668481 : Int) = (3354620639724436218049 : Int) * 2256942342559 * 2256942342559 := rfl
  have hBridge8 : (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) = N3.frac (3354620639724436218049) (5093788737635706502668481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F00LogY ^ 2) = (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) := pow_two q11EdgeS001G027082F00LogY
  have hBridge10 : (q11EdgeS001G027082F00LogY ^ 2) = N3.frac (3354620639724436218049) (5093788737635706502668481) := hBridge9.trans hBridge8
  have hInt11 : (25946683703664364416064860682931985440773790847361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132166925228721460643916511962092198754340994085737439285346381720656728641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11253479636465185698937367260643138273366401 : Int) * (3354620639724436218049 : Int) * (132166925228721460643916511962092198754340994085737439285346381720656728641 : Int) = (37751155057204757178355207099469031121991019137930358444106371649 : Int) * 25946683703664364416064860682931985440773790847361 * 5093788737635706502668481 := rfl
  have hBridge15 : (q11EdgeS001G027082F00LogP2 * (q11EdgeS001G027082F00LogY ^ 2)) = N3.frac (37751155057204757178355207099469031121991019137930358444106371649) (132166925228721460643916511962092198754340994085737439285346381720656728641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132166925228721460643916511962092198754340994085737439285346381720656728641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (132166925228721460643916511962092198754340994085737439285346381720656728641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37751155057204757178355207099469031121991019137930358444106371649 : Int) * 132166925228721460643916511962092198754340994085737439285346381720656728641 = (37751155057204757178355207099469031121991019137930358444106371649 : Int) * 132166925228721460643916511962092198754340994085737439285346381720656728641 := rfl
  have hBridge19 : (q11EdgeS001G027082F00LogP2 * (q11EdgeS001G027082F00LogY ^ 2)) = q11EdgeS001G027082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F00LogY ^ 2) 2 q11EdgeS001G027082F00LogP2 q11EdgeS001G027082F00LogP3 q11EdgeS001G027082F00LogP2_exact hBridge19
theorem q11EdgeS001G027082F00LogP4_exact : (q11EdgeS001G027082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G027082F00LogP4 := by
  have hBridge1 : q11EdgeS001G027082F00LogP4 = N3.frac (126640803928336608076116576348697168536649899434758621240492611401531235541865195692801) (673230395218001898943767844222926797102596327635855206351866186038336701927694181123139654400664321) := rfl
  have hBridge2 : q11EdgeS001G027082F00LogP3 = N3.frac (37751155057204757178355207099469031121991019137930358444106371649) (132166925228721460643916511962092198754340994085737439285346381720656728641) := rfl
  have hBridge3 : q11EdgeS001G027082F00LogY = N3.frac (57919087007) (2256942342559) := rfl
  have hInt4 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57919087007 : Int) * (57919087007 : Int) * (5093788737635706502668481 : Int) = (3354620639724436218049 : Int) * 2256942342559 * 2256942342559 := rfl
  have hBridge8 : (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) = N3.frac (3354620639724436218049) (5093788737635706502668481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F00LogY ^ 2) = (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) := pow_two q11EdgeS001G027082F00LogY
  have hBridge10 : (q11EdgeS001G027082F00LogY ^ 2) = N3.frac (3354620639724436218049) (5093788737635706502668481) := hBridge9.trans hBridge8
  have hInt11 : (132166925228721460643916511962092198754340994085737439285346381720656728641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (673230395218001898943767844222926797102596327635855206351866186038336701927694181123139654400664321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37751155057204757178355207099469031121991019137930358444106371649 : Int) * (3354620639724436218049 : Int) * (673230395218001898943767844222926797102596327635855206351866186038336701927694181123139654400664321 : Int) = (126640803928336608076116576348697168536649899434758621240492611401531235541865195692801 : Int) * 132166925228721460643916511962092198754340994085737439285346381720656728641 * 5093788737635706502668481 := rfl
  have hBridge15 : (q11EdgeS001G027082F00LogP3 * (q11EdgeS001G027082F00LogY ^ 2)) = N3.frac (126640803928336608076116576348697168536649899434758621240492611401531235541865195692801) (673230395218001898943767844222926797102596327635855206351866186038336701927694181123139654400664321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (673230395218001898943767844222926797102596327635855206351866186038336701927694181123139654400664321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (673230395218001898943767844222926797102596327635855206351866186038336701927694181123139654400664321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (126640803928336608076116576348697168536649899434758621240492611401531235541865195692801 : Int) * 673230395218001898943767844222926797102596327635855206351866186038336701927694181123139654400664321 = (126640803928336608076116576348697168536649899434758621240492611401531235541865195692801 : Int) * 673230395218001898943767844222926797102596327635855206351866186038336701927694181123139654400664321 := rfl
  have hBridge19 : (q11EdgeS001G027082F00LogP3 * (q11EdgeS001G027082F00LogY ^ 2)) = q11EdgeS001G027082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F00LogY ^ 2) 3 q11EdgeS001G027082F00LogP3 q11EdgeS001G027082F00LogP4 q11EdgeS001G027082F00LogP3_exact hBridge19
theorem q11EdgeS001G027082F00LogP5_exact : (q11EdgeS001G027082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G027082F00LogP5 := by
  have hBridge1 : q11EdgeS001G027082F00LogP5 = N3.frac (424831854689293447439923864767457424826795318804201113591433015121243507253364439670335171894913040855565249) (3429293404995493672518532083678140314615555981831222662291322976076003300988828930775251263313048878475465318292525627966401) := rfl
  have hBridge2 : q11EdgeS001G027082F00LogP4 = N3.frac (126640803928336608076116576348697168536649899434758621240492611401531235541865195692801) (673230395218001898943767844222926797102596327635855206351866186038336701927694181123139654400664321) := rfl
  have hBridge3 : q11EdgeS001G027082F00LogY = N3.frac (57919087007) (2256942342559) := rfl
  have hInt4 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57919087007 : Int) * (57919087007 : Int) * (5093788737635706502668481 : Int) = (3354620639724436218049 : Int) * 2256942342559 * 2256942342559 := rfl
  have hBridge8 : (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) = N3.frac (3354620639724436218049) (5093788737635706502668481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F00LogY ^ 2) = (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) := pow_two q11EdgeS001G027082F00LogY
  have hBridge10 : (q11EdgeS001G027082F00LogY ^ 2) = N3.frac (3354620639724436218049) (5093788737635706502668481) := hBridge9.trans hBridge8
  have hInt11 : (673230395218001898943767844222926797102596327635855206351866186038336701927694181123139654400664321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3429293404995493672518532083678140314615555981831222662291322976076003300988828930775251263313048878475465318292525627966401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126640803928336608076116576348697168536649899434758621240492611401531235541865195692801 : Int) * (3354620639724436218049 : Int) * (3429293404995493672518532083678140314615555981831222662291322976076003300988828930775251263313048878475465318292525627966401 : Int) = (424831854689293447439923864767457424826795318804201113591433015121243507253364439670335171894913040855565249 : Int) * 673230395218001898943767844222926797102596327635855206351866186038336701927694181123139654400664321 * 5093788737635706502668481 := rfl
  have hBridge15 : (q11EdgeS001G027082F00LogP4 * (q11EdgeS001G027082F00LogY ^ 2)) = N3.frac (424831854689293447439923864767457424826795318804201113591433015121243507253364439670335171894913040855565249) (3429293404995493672518532083678140314615555981831222662291322976076003300988828930775251263313048878475465318292525627966401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3429293404995493672518532083678140314615555981831222662291322976076003300988828930775251263313048878475465318292525627966401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3429293404995493672518532083678140314615555981831222662291322976076003300988828930775251263313048878475465318292525627966401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (424831854689293447439923864767457424826795318804201113591433015121243507253364439670335171894913040855565249 : Int) * 3429293404995493672518532083678140314615555981831222662291322976076003300988828930775251263313048878475465318292525627966401 = (424831854689293447439923864767457424826795318804201113591433015121243507253364439670335171894913040855565249 : Int) * 3429293404995493672518532083678140314615555981831222662291322976076003300988828930775251263313048878475465318292525627966401 := rfl
  have hBridge19 : (q11EdgeS001G027082F00LogP4 * (q11EdgeS001G027082F00LogY ^ 2)) = q11EdgeS001G027082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F00LogY ^ 2) 4 q11EdgeS001G027082F00LogP4 q11EdgeS001G027082F00LogP5 q11EdgeS001G027082F00LogP4_exact hBridge19
theorem q11EdgeS001G027082F00LogP6_exact : (q11EdgeS001G027082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G027082F00LogP6 := by
  have hBridge1 : q11EdgeS001G027082F00LogP6 = N3.frac (1425149708153116313227284380372893218602395152380306175191737313974694542017633227099400557992169662228106522485710023239710979201) (17468096124414449321943437244597534834483018264343540115768319179684127861136389389385051906716878163554196942394018492665321239362916977547909706881) := rfl
  have hBridge2 : q11EdgeS001G027082F00LogP5 = N3.frac (424831854689293447439923864767457424826795318804201113591433015121243507253364439670335171894913040855565249) (3429293404995493672518532083678140314615555981831222662291322976076003300988828930775251263313048878475465318292525627966401) := rfl
  have hBridge3 : q11EdgeS001G027082F00LogY = N3.frac (57919087007) (2256942342559) := rfl
  have hInt4 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57919087007 : Int) * (57919087007 : Int) * (5093788737635706502668481 : Int) = (3354620639724436218049 : Int) * 2256942342559 * 2256942342559 := rfl
  have hBridge8 : (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) = N3.frac (3354620639724436218049) (5093788737635706502668481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F00LogY ^ 2) = (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) := pow_two q11EdgeS001G027082F00LogY
  have hBridge10 : (q11EdgeS001G027082F00LogY ^ 2) = N3.frac (3354620639724436218049) (5093788737635706502668481) := hBridge9.trans hBridge8
  have hInt11 : (3429293404995493672518532083678140314615555981831222662291322976076003300988828930775251263313048878475465318292525627966401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17468096124414449321943437244597534834483018264343540115768319179684127861136389389385051906716878163554196942394018492665321239362916977547909706881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (424831854689293447439923864767457424826795318804201113591433015121243507253364439670335171894913040855565249 : Int) * (3354620639724436218049 : Int) * (17468096124414449321943437244597534834483018264343540115768319179684127861136389389385051906716878163554196942394018492665321239362916977547909706881 : Int) = (1425149708153116313227284380372893218602395152380306175191737313974694542017633227099400557992169662228106522485710023239710979201 : Int) * 3429293404995493672518532083678140314615555981831222662291322976076003300988828930775251263313048878475465318292525627966401 * 5093788737635706502668481 := rfl
  have hBridge15 : (q11EdgeS001G027082F00LogP5 * (q11EdgeS001G027082F00LogY ^ 2)) = N3.frac (1425149708153116313227284380372893218602395152380306175191737313974694542017633227099400557992169662228106522485710023239710979201) (17468096124414449321943437244597534834483018264343540115768319179684127861136389389385051906716878163554196942394018492665321239362916977547909706881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17468096124414449321943437244597534834483018264343540115768319179684127861136389389385051906716878163554196942394018492665321239362916977547909706881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17468096124414449321943437244597534834483018264343540115768319179684127861136389389385051906716878163554196942394018492665321239362916977547909706881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1425149708153116313227284380372893218602395152380306175191737313974694542017633227099400557992169662228106522485710023239710979201 : Int) * 17468096124414449321943437244597534834483018264343540115768319179684127861136389389385051906716878163554196942394018492665321239362916977547909706881 = (1425149708153116313227284380372893218602395152380306175191737313974694542017633227099400557992169662228106522485710023239710979201 : Int) * 17468096124414449321943437244597534834483018264343540115768319179684127861136389389385051906716878163554196942394018492665321239362916977547909706881 := rfl
  have hBridge19 : (q11EdgeS001G027082F00LogP5 * (q11EdgeS001G027082F00LogY ^ 2)) = q11EdgeS001G027082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F00LogY ^ 2) 5 q11EdgeS001G027082F00LogP5 q11EdgeS001G027082F00LogP6 q11EdgeS001G027082F00LogP5_exact hBridge19
def q11EdgeS001G027082F00LogPositive : QI := ⟨((2342815278203 : Rat) / 1099511627776), ((2342815278205 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G027082F00LogPositive_exact : logPos q11EdgeS001G027082F00LogArgument q11EdgeS001G027082F00LogK = q11EdgeS001G027082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G027082F00LogArgument q11EdgeS001G027082F00LogK q11EdgeS001G027082F00LogDown q11EdgeS001G027082F00LogUp q11EdgeS001G027082F00LogY q11EdgeS001G027082F00LogH0 q11EdgeS001G027082F00LogP6 q11EdgeS001G027082F00LogPositive
    q11EdgeS001G027082F00LogDown_exact q11EdgeS001G027082F00LogUp_exact q11EdgeS001G027082F00LogY_exact q11EdgeS001G027082F00LogH0_exact q11EdgeS001G027082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F00LogDown = N3.frac (1157430714783) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G027082F00LogUp = N3.frac (36169709837) (34359738368) := rfl
  have hBridge6 : q11EdgeS001G027082F00LogY = N3.frac (57919087007) (2256942342559) := rfl
  have hBridge7 : q11EdgeS001G027082F00LogH0 = N3.frac (11885111169148438491732892207634927933775126848907537988737956544938195991616497529345236665813624111409504846584833642207997548) (11882501648309385575276713669944756190142901477045186524839434112103351437926292245136245627379714363917487327883601300903579465) := rfl
  have hBridge8 : q11EdgeS001G027082F00LogP6 = N3.frac (1425149708153116313227284380372893218602395152380306175191737313974694542017633227099400557992169662228106522485710023239710979201) (17468096124414449321943437244597534834483018264343540115768319179684127861136389389385051906716878163554196942394018492665321239362916977547909706881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1157430714783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1157430714782 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G027082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2256942342559 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2256942342558 rfl
  have hInt15 : (0 : Int) * 2256942342559 ≤ (57919087007 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57919087007 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G027082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11882501648309385575276713669944756190142901477045186524839434112103351437926292245136245627379714363917487327883601300903579465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26818121105596563442250989984888215987899236084567504440866212866310472209028207096915033680376793165496234473978812439742504481125307950935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57919087007 : Int) * (11885111169148438491732892207634927933775126848907537988737956544938195991616497529345236665813624111409504846584833642207997548 : Int) * (26818121105596563442250989984888215987899236084567504440866212866310472209028207096915033680376793165496234473978812439742504481125307950935 : Int) = (688374787893775903100865233977759700688496305934337435667871491249660479076054562978747298188265877354720172616135166529665717573854658836 : Int) * 2256942342559 * 11882501648309385575276713669944756190142901477045186524839434112103351437926292245136245627379714363917487327883601300903579465 := rfl
  have hBridge21 : (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogH0) = N3.frac (688374787893775903100865233977759700688496305934337435667871491249660479076054562978747298188265877354720172616135166529665717573854658836) (26818121105596563442250989984888215987899236084567504440866212866310472209028207096915033680376793165496234473978812439742504481125307950935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (26818121105596563442250989984888215987899236084567504440866212866310472209028207096915033680376793165496234473978812439742504481125307950935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26818121105596563442250989984888215987899236084567504440866212866310472209028207096915033680376793165496234473978812439742504481125307950935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (688374787893775903100865233977759700688496305934337435667871491249660479076054562978747298188265877354720172616135166529665717573854658836 : Int) * (26818121105596563442250989984888215987899236084567504440866212866310472209028207096915033680376793165496234473978812439742504481125307950935 : Int) = (1376749575787551806201730467955519401376992611868674871335742982499320958152109125957494596376531754709440345232270333059331435147709317672 : Int) * 1 * 26818121105596563442250989984888215987899236084567504440866212866310472209028207096915033680376793165496234473978812439742504481125307950935 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogH0)) = N3.frac (1376749575787551806201730467955519401376992611868674871335742982499320958152109125957494596376531754709440345232270333059331435147709317672) (26818121105596563442250989984888215987899236084567504440866212866310472209028207096915033680376793165496234473978812439742504481125307950935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17468096124414449321943437244597534834483018264343540115768319179684127861136389389385051906716878163554196942394018492665321239362916977547909706881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39424485787081736364855010417318368536494707573232291731221140343514304776584040924277890658803400549235403184522791274425636277549999004062411341501819181448479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57919087007 : Int) * (1425149708153116313227284380372893218602395152380306175191737313974694542017633227099400557992169662228106522485710023239710979201 : Int) * (39424485787081736364855010417318368536494707573232291731221140343514304776584040924277890658803400549235403184522791274425636277549999004062411341501819181448479 : Int) = (82543369944521001024002148993149685432552395769309976514229618395588810175367316208584371155892823891295503156714040750192812221875886341407 : Int) * 2256942342559 * 17468096124414449321943437244597534834483018264343540115768319179684127861136389389385051906716878163554196942394018492665321239362916977547909706881 := rfl
  have hBridge31 : (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogP6) = N3.frac (82543369944521001024002148993149685432552395769309976514229618395588810175367316208584371155892823891295503156714040750192812221875886341407) (39424485787081736364855010417318368536494707573232291731221140343514304776584040924277890658803400549235403184522791274425636277549999004062411341501819181448479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2256942342559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57919087007 : Int) * (57919087007 : Int) * (5093788737635706502668481 : Int) = (3354620639724436218049 : Int) * 2256942342559 * 2256942342559 := rfl
  have hBridge36 : (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) = N3.frac (3354620639724436218049) (5093788737635706502668481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G027082F00LogY ^ 2) = (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogY) := pow_two q11EdgeS001G027082F00LogY
  have hBridge38 : (q11EdgeS001G027082F00LogY ^ 2) = N3.frac (3354620639724436218049) (5093788737635706502668481) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5093788737635706502668481 - (3354620639724436218049 : Int) * 1) * (5093788737635706502668481 : Int) = (5090434116995982066450432 : Int) * 1 * 5093788737635706502668481 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G027082F00LogY ^ 2)) = N3.frac (5090434116995982066450432) (5093788737635706502668481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39424485787081736364855010417318368536494707573232291731221140343514304776584040924277890658803400549235403184522791274425636277549999004062411341501819181448479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5093788737635706502668481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39398521971041487086829103780490211564586778238030582040391802904446461893621646324511128996997794665176496566240161711447353479523119835621678526626465409138688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5090434116995982066450432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (82543369944521001024002148993149685432552395769309976514229618395588810175367316208584371155892823891295503156714040750192812221875886341407 : Int) * 5093788737635706502668481 * (39398521971041487086829103780490211564586778238030582040391802904446461893621646324511128996997794665176496566240161711447353479523119835621678526626465409138688 : Int) = (82543369944521001024002148993149685432552395769309976514229618395588810175367316208584371155892823891295503156714040750192812221875886341407 : Int) * 39424485787081736364855010417318368536494707573232291731221140343514304776584040924277890658803400549235403184522791274425636277549999004062411341501819181448479 * (5090434116995982066450432 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogP6) / ((1 : Rat) - (q11EdgeS001G027082F00LogY ^ 2))) = N3.frac (82543369944521001024002148993149685432552395769309976514229618395588810175367316208584371155892823891295503156714040750192812221875886341407) (39398521971041487086829103780490211564586778238030582040391802904446461893621646324511128996997794665176496566240161711447353479523119835621678526626465409138688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39398521971041487086829103780490211564586778238030582040391802904446461893621646324511128996997794665176496566240161711447353479523119835621678526626465409138688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19699260985520743543414551890245105782293389119015291020195901452223230946810823162255564498498897332588248283120080855723676739761559917810839263313232704569344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (82543369944521001024002148993149685432552395769309976514229618395588810175367316208584371155892823891295503156714040750192812221875886341407 : Int) * (19699260985520743543414551890245105782293389119015291020195901452223230946810823162255564498498897332588248283120080855723676739761559917810839263313232704569344 : Int) = (82543369944521001024002148993149685432552395769309976514229618395588810175367316208584371155892823891295503156714040750192812221875886341407 : Int) * 1 * 39398521971041487086829103780490211564586778238030582040391802904446461893621646324511128996997794665176496566240161711447353479523119835621678526626465409138688 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogP6) / ((1 : Rat) - (q11EdgeS001G027082F00LogY ^ 2)))) = N3.frac (82543369944521001024002148993149685432552395769309976514229618395588810175367316208584371155892823891295503156714040750192812221875886341407) (19699260985520743543414551890245105782293389119015291020195901452223230946810823162255564498498897332588248283120080855723676739761559917810839263313232704569344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G027082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G027082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G027082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G027082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((36169709837 : Int) * 1099511627776 - (1157430714783 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G027082F00LogUp - q11EdgeS001G027082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1157430714783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1157430714783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1157430714783 : Int) = (1 : Int) * 1099511627776 * (1157430714783 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G027082F00LogUp - q11EdgeS001G027082F00LogDown) / q11EdgeS001G027082F00LogDown) = N3.frac (1) (1157430714783) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (26818121105596563442250989984888215987899236084567504440866212866310472209028207096915033680376793165496234473978812439742504481125307950935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19699260985520743543414551890245105782293389119015291020195901452223230946810823162255564498498897332588248283120080855723676739761559917810839263313232704569344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (464339723230131812094771580270063207725487029233931859761760534230976158031969403110309734607474008553865852387830477313486666008665340919826925492383342321991680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1376749575787551806201730467955519401376992611868674871335742982499320958152109125957494596376531754709440345232270333059331435147709317672 : Int) * 19699260985520743543414551890245105782293389119015291020195901452223230946810823162255564498498897332588248283120080855723676739761559917810839263313232704569344 - (82543369944521001024002148993149685432552395769309976514229618395588810175367316208584371155892823891295503156714040750192812221875886341407 : Int) * 26818121105596563442250989984888215987899236084567504440866212866310472209028207096915033680376793165496234473978812439742504481125307950935) * (464339723230131812094771580270063207725487029233931859761760534230976158031969403110309734607474008553865852387830477313486666008665340919826925492383342321991680 : Int) = (23837595276015983569089541117502924672086899809668036116151458914371784523700239017816709292913000811942209270517065149859517151448012658324951114398850276815251 : Int) * 26818121105596563442250989984888215987899236084567504440866212866310472209028207096915033680376793165496234473978812439742504481125307950935 * 19699260985520743543414551890245105782293389119015291020195901452223230946810823162255564498498897332588248283120080855723676739761559917810839263313232704569344 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogP6) / ((1 : Rat) - (q11EdgeS001G027082F00LogY ^ 2))))) = N3.frac (23837595276015983569089541117502924672086899809668036116151458914371784523700239017816709292913000811942209270517065149859517151448012658324951114398850276815251) (464339723230131812094771580270063207725487029233931859761760534230976158031969403110309734607474008553865852387830477313486666008665340919826925492383342321991680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G027082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (464339723230131812094771580270063207725487029233931859761760534230976158031969403110309734607474008553865852387830477313486666008665340919826925492383342321991680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (44282886813176327905156286265379257938908293651002107597518971846673599055478039084464047871348763327967248190672919970844904518953832714064304875601133568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((23837595276015983569089541117502924672086899809668036116151458914371784523700239017816709292913000811942209270517065149859517151448012658324951114398850276815251 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 464339723230131812094771580270063207725487029233931859761760534230976158031969403110309734607474008553865852387830477313486666008665340919826925492383342321991680) * (44282886813176327905156286265379257938908293651002107597518971846673599055478039084464047871348763327967248190672919970844904518953832714064304875601133568000000000000000000000 : Int) = (94357004662787399607709205875951967579735692114437719438405334128974468709836154815662666827154885125316023883315955012702355136861991199612848450414139123913382816904066801443 : Int) * 464339723230131812094771580270063207725487029233931859761760534230976158031969403110309734607474008553865852387830477313486666008665340919826925492383342321991680 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogP6) / ((1 : Rat) - (q11EdgeS001G027082F00LogY ^ 2))))) + ((q11EdgeS001G027082F00LogK : Rat) * L2.lo)) = N3.frac (94357004662787399607709205875951967579735692114437719438405334128974468709836154815662666827154885125316023883315955012702355136861991199612848450414139123913382816904066801443) (44282886813176327905156286265379257938908293651002107597518971846673599055478039084464047871348763327967248190672919970844904518953832714064304875601133568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (26818121105596563442250989984888215987899236084567504440866212866310472209028207096915033680376793165496234473978812439742504481125307950935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19699260985520743543414551890245105782293389119015291020195901452223230946810823162255564498498897332588248283120080855723676739761559917810839263313232704569344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3250378062610922684663401061890442454078409204637523018332323739616833106223785821772168142252318059877060966714813341194406662060657386438788478446683396253941760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1376749575787551806201730467955519401376992611868674871335742982499320958152109125957494596376531754709440345232270333059331435147709317672 : Int) * 19699260985520743543414551890245105782293389119015291020195901452223230946810823162255564498498897332588248283120080855723676739761559917810839263313232704569344 + (82543369944521001024002148993149685432552395769309976514229618395588810175367316208584371155892823891295503156714040750192812221875886341407 : Int) * 26818121105596563442250989984888215987899236084567504440866212866310472209028207096915033680376793165496234473978812439742504481125307950935) * (3250378062610922684663401061890442454078409204637523018332323739616833106223785821772168142252318059877060966714813341194406662060657386438788478446683396253941760 : Int) = (166863166932111885010866099904212403042529007835415649005802503004474783915597447195261272408262220032428307375064087933144136101851722055838285834010994430371067 : Int) * 26818121105596563442250989984888215987899236084567504440866212866310472209028207096915033680376793165496234473978812439742504481125307950935 * 19699260985520743543414551890245105782293389119015291020195901452223230946810823162255564498498897332588248283120080855723676739761559917810839263313232704569344 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogP6) / ((1 : Rat) - (q11EdgeS001G027082F00LogY ^ 2))))) = N3.frac (166863166932111885010866099904212403042529007835415649005802503004474783915597447195261272408262220032428307375064087933144136101851722055838285834010994430371067) (3250378062610922684663401061890442454078409204637523018332323739616833106223785821772168142252318059877060966714813341194406662060657386438788478446683396253941760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3250378062610922684663401061890442454078409204637523018332323739616833106223785821772168142252318059877060966714813341194406662060657386438788478446683396253941760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1157430714783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3250378062610922684663401061890442454078409204637523018332323739616833106223785821772168142252318059877060966714813341194406662060657386438788478446683396253941760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((166863166932111885010866099904212403042529007835415649005802503004474783915597447195261272408262220032428307375064087933144136101851722055838285834010994430371067 : Int) * 1157430714783 + (1 : Int) * 3250378062610922684663401061890442454078409204637523018332323739616833106223785821772168142252318059877060966714813341194406662060657386438788478446683396253941760) * (3250378062610922684663401061890442454078409204637523018332323739616833106223785821772168142252318059877060966714813341194406662060657386438788478446683396253941760 : Int) = (166863166934920155105219278785540121116036809359440006813993906204544395195985784525732111885236304229559445657198339030790137166704739105013244082902596048577787 : Int) * 3250378062610922684663401061890442454078409204637523018332323739616833106223785821772168142252318059877060966714813341194406662060657386438788478446683396253941760 * 1157430714783 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogP6) / ((1 : Rat) - (q11EdgeS001G027082F00LogY ^ 2))))) + ((q11EdgeS001G027082F00LogUp - q11EdgeS001G027082F00LogDown) / q11EdgeS001G027082F00LogDown)) = N3.frac (166863166934920155105219278785540121116036809359440006813993906204544395195985784525732111885236304229559445657198339030790137166704739105013244082902596048577787) (3250378062610922684663401061890442454078409204637523018332323739616833106223785821772168142252318059877060966714813341194406662060657386438788478446683396253941760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G027082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3250378062610922684663401061890442454078409204637523018332323739616833106223785821772168142252318059877060966714813341194406662060657386438788478446683396253941760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (309980207692234295336094003857654805572358055557014753182632802926715193388346273591248335099441343295770737334710439795914331632676828998450134129207934976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((166863166934920155105219278785540121116036809359440006813993906204544395195985784525732111885236304229559445657198339030790137166704739105013244082902596048577787 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 3250378062610922684663401061890442454078409204637523018332323739616833106223785821772168142252318059877060966714813341194406662060657386438788478446683396253941760) * (309980207692234295336094003857654805572358055557014753182632802926715193388346273591248335099441343295770737334710439795914331632676828998450134129207934976000000000000000000000 : Int) = (660499032639779614763743763293419565338863757181037932225450585955763029834465216985611572582251540543815301833474120731292880230524734536084056724566894577975210807666775008779 : Int) * 3250378062610922684663401061890442454078409204637523018332323739616833106223785821772168142252318059877060966714813341194406662060657386438788478446683396253941760 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogP6) / ((1 : Rat) - (q11EdgeS001G027082F00LogY ^ 2))))) + ((q11EdgeS001G027082F00LogUp - q11EdgeS001G027082F00LogDown) / q11EdgeS001G027082F00LogDown)) + ((q11EdgeS001G027082F00LogK : Rat) * L2.hi)) = N3.frac (660499032639779614763743763293419565338863757181037932225450585955763029834465216985611572582251540543815301833474120731292880230524734536084056724566894577975210807666775008779) (309980207692234295336094003857654805572358055557014753182632802926715193388346273591248335099441343295770737334710439795914331632676828998450134129207934976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (44282886813176327905156286265379257938908293651002107597518971846673599055478039084464047871348763327967248190672919970844904518953832714064304875601133568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2342815278203 : Int) * 44282886813176327905156286265379257938908293651002107597518971846673599055478039084464047871348763327967248190672919970844904518953832714064304875601133568000000000000000000000 ≤ (94357004662787399607709205875951967579735692114437719438405334128974468709836154815662666827154885125316023883315955012702355136861991199612848450414139123913382816904066801443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5336968881855786109437731736039540514862869873495518294752585401669034800454294372762073954918466057092993254993623582167728037222962755570282483648089940818657688834715680768 rfl
  have hInt114 : (94357004662787399607709205875951967579735692114437719438405334128974468709836154815662666827154885125316023883315955012702355136861991199612848450414139123913382816904066801443 : Int) * 1099511627776 < ((2342815278203 : Int)+1) * 44282886813176327905156286265379257938908293651002107597518971846673599055478039084464047871348763327967248190672919970844904518953832714064304875601133568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38945917931320541795718554529339717424045423777506589302766386445004564255023744711701973916430297270874254935679296388677176481730869958494022391953043627181342311165284319231 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogP6) / ((1 : Rat) - (q11EdgeS001G027082F00LogY ^ 2))))) + ((q11EdgeS001G027082F00LogK : Rat) * L2.lo))) = N3.frac (2342815278203) 1099511627776 := root129_rdn_cert (2342815278203 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (309980207692234295336094003857654805572358055557014753182632802926715193388346273591248335099441343295770737334710439795914331632676828998450134129207934976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2342815278205 : Int)-1) * 309980207692234295336094003857654805572358055557014753182632802926715193388346273591248335099441343295770737334710439795914331632676828998450134129207934976000000000000000000000 < (660499032639779614763743763293419565338863757181037932225450585955763029834465216985611572582251540543815301833474120731292880230524734536084056724566894577975210807666775008779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21847040605133516047992463058911310306218821104075369345452439422366179135657765125074291953432522998039294185954396703178325171579743248661683069130530210443450494954980245503 rfl
  have hInt118 : (660499032639779614763743763293419565338863757181037932225450585955763029834465216985611572582251540543815301833474120731292880230524734536084056724566894577975210807666775008779 : Int) * 1099511627776 ≤ (2342815278205 : Int) * 309980207692234295336094003857654805572358055557014753182632802926715193388346273591248335099441343295770737334710439795914331632676828998450134129207934976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 288133167087100779288101540798743495266139234452939383837180363504349014252688508466174043146008820297731443148756043092736006461097085749788451060077404765556549505045019754496 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogP6) / ((1 : Rat) - (q11EdgeS001G027082F00LogY ^ 2))))) + ((q11EdgeS001G027082F00LogUp - q11EdgeS001G027082F00LogDown) / q11EdgeS001G027082F00LogDown)) + ((q11EdgeS001G027082F00LogK : Rat) * L2.hi))) = N3.frac (2342815278205) 1099511627776 := root129_rup_cert (2342815278205 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G027082F00LogPositive.lo = N3.frac (2342815278203) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G027082F00LogPositive.hi = N3.frac (2342815278205) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2342815278203 : Int) * 1099511627776 = (2342815278203 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogP6) / ((1 : Rat) - (q11EdgeS001G027082F00LogY ^ 2))))) + ((q11EdgeS001G027082F00LogK : Rat) * L2.lo))) = q11EdgeS001G027082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2342815278205 : Int) * 1099511627776 = (2342815278205 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G027082F00LogY * q11EdgeS001G027082F00LogP6) / ((1 : Rat) - (q11EdgeS001G027082F00LogY ^ 2))))) + ((q11EdgeS001G027082F00LogUp - q11EdgeS001G027082F00LogDown) / q11EdgeS001G027082F00LogDown)) + ((q11EdgeS001G027082F00LogK : Rat) * L2.hi))) = q11EdgeS001G027082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G027082F00LogValue : QI := ⟨((2342815278203 : Rat) / 1099511627776), ((2342815278205 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G027082F00LogValue_exact : logI q11EdgeS001G027082F00LogArgument = q11EdgeS001G027082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G027082F00LogArgument q11EdgeS001G027082F00LogK q11EdgeS001G027082F00LogPositive q11EdgeS001G027082F00LogValue q11EdgeS001G027082F00LogK_exact q11EdgeS001G027082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F00LogArgument = N3.frac (826826424874428335841644780225452789774441) (98181391841682553141533422393886025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98181391841682553141533422393886025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98181391841682553141533422393886024999999 rfl
  have hInt7 : (0 : Int) * 98181391841682553141533422393886025000000 < (826826424874428335841644780225452789774441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 826826424874428335841644780225452789774440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G027082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082F00LogPositive.lo = N3.frac (2342815278203) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G027082F00LogPositive.hi = N3.frac (2342815278205) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G027082F00LogValue.lo = N3.frac (2342815278203) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G027082F00LogValue.hi = N3.frac (2342815278205) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2342815278203 : Int) * 1099511627776 = (2342815278203 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G027082F00LogPositive.lo = q11EdgeS001G027082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2342815278205 : Int) * 1099511627776 = (2342815278205 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G027082F00LogPositive.hi = q11EdgeS001G027082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G027082F00AtanMagnitude : Rat := ((908543517321148709229 : Rat) / 37082367887500000000)
def q11EdgeS001G027082F00AtanReduced : Rat := ((37082367887500000000 : Rat) / 908543517321148709229)
def q11EdgeS001G027082F00AtanRatio : Rat := ((37082367887500000000 : Rat) / 908543517321148709229)
def q11EdgeS001G027082F00AtanDown : Rat := ((44876765835 : Rat) / 1099511627776)
def q11EdgeS001G027082F00AtanUp : Rat := ((11219191459 : Rat) / 274877906944)
def q11EdgeS001G027082F00AtanIndex : Nat := 0
theorem q11EdgeS001G027082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G027082F00AtanArgument = q11EdgeS001G027082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G027082F00AtanArgument = N3.frac (908543517321148709229) (37082367887500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt5 : (0 : Int) * 37082367887500000000 ≤ (908543517321148709229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908543517321148709229 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G027082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G027082F00AtanMagnitude = N3.frac (908543517321148709229) (37082367887500000000) := rfl
  have hInt8 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (908543517321148709229 : Int) * 37082367887500000000 = (908543517321148709229 : Int) * 37082367887500000000 := rfl
  have hBridge11 : q11EdgeS001G027082F00AtanArgument = q11EdgeS001G027082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G027082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G027082F00AtanMagnitude = q11EdgeS001G027082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G027082F00AtanMagnitude = N3.frac (908543517321148709229) (37082367887500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt5 : (1 : Int) * 37082367887500000000 < (908543517321148709229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 871461149433648709228 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G027082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (37082367887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (908543517321148709229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (908543517321148709229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 37082367887500000000 * (908543517321148709229 : Int) = (37082367887500000000 : Int) * 1 * (908543517321148709229 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G027082F00AtanMagnitude) = N3.frac (37082367887500000000) (908543517321148709229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G027082F00AtanReduced = N3.frac (37082367887500000000) (908543517321148709229) := rfl
  have hInt14 : (908543517321148709229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (908543517321148709229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (37082367887500000000 : Int) * 908543517321148709229 = (37082367887500000000 : Int) * 908543517321148709229 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G027082F00AtanMagnitude) = q11EdgeS001G027082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G027082F00AtanIndex_exact : atIdx q11EdgeS001G027082F00AtanReduced = q11EdgeS001G027082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G027082F00AtanReduced = N3.frac (37082367887500000000) (908543517321148709229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (908543517321148709229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 908543517321148709228 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (37082367887500000000 : Int) * 8 < (1 : Int) * 908543517321148709229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 611884574221148709228 rfl
  have hBridge13 : q11EdgeS001G027082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G027082F00AtanIndex]
theorem q11EdgeS001G027082F00AtanRatio_exact : (q11EdgeS001G027082F00AtanReduced - (q11EdgeS001G027082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G027082F00AtanReduced * ((q11EdgeS001G027082F00AtanIndex : Rat) / 4)) = q11EdgeS001G027082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G027082F00AtanReduced = N3.frac (37082367887500000000) (908543517321148709229) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G027082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G027082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G027082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G027082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (908543517321148709229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (908543517321148709229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((37082367887500000000 : Int) * 1 - (0 : Int) * 908543517321148709229) * (908543517321148709229 : Int) = (37082367887500000000 : Int) * 908543517321148709229 * 1 := rfl
  have hBridge16 : (q11EdgeS001G027082F00AtanReduced - ((q11EdgeS001G027082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (37082367887500000000) (908543517321148709229) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (908543517321148709229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37082367887500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 908543517321148709229 * 1 := rfl
  have hBridge22 : (q11EdgeS001G027082F00AtanReduced * ((q11EdgeS001G027082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G027082F00AtanReduced * ((q11EdgeS001G027082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (908543517321148709229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (908543517321148709229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (37082367887500000000 : Int) * 1 * (908543517321148709229 : Int) = (37082367887500000000 : Int) * 908543517321148709229 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082F00AtanReduced - ((q11EdgeS001G027082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082F00AtanReduced * ((q11EdgeS001G027082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (37082367887500000000) (908543517321148709229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G027082F00AtanRatio = N3.frac (37082367887500000000) (908543517321148709229) := rfl
  have hInt35 : (908543517321148709229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (908543517321148709229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (37082367887500000000 : Int) * 908543517321148709229 = (37082367887500000000 : Int) * 908543517321148709229 := rfl
  have hBridge38 : ((q11EdgeS001G027082F00AtanReduced - ((q11EdgeS001G027082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082F00AtanReduced * ((q11EdgeS001G027082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G027082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G027082F00AtanDown_exact : rdn q11EdgeS001G027082F00AtanRatio = q11EdgeS001G027082F00AtanDown := by
  have hBridge1 : q11EdgeS001G027082F00AtanRatio = N3.frac (37082367887500000000) (908543517321148709229) := rfl
  have hInt2 : 0 < (908543517321148709229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (44876765835 : Int) * 908543517321148709229 ≤ (37082367887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45138325917663608785 rfl
  have hInt4 : (37082367887500000000 : Int) * 1099511627776 < ((44876765835 : Int)+1) * 908543517321148709229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 863405191403485100443 rfl
  have hBridge5 : (rdn q11EdgeS001G027082F00AtanRatio) = N3.frac (44876765835) 1099511627776 := root129_rdn_cert (44876765835 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082F00AtanDown = N3.frac (44876765835) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44876765835 : Int) * 1099511627776 = (44876765835 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G027082F00AtanRatio) = q11EdgeS001G027082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G027082F00AtanUp_exact : rup q11EdgeS001G027082F00AtanRatio = q11EdgeS001G027082F00AtanUp := by
  have hBridge1 : q11EdgeS001G027082F00AtanRatio = N3.frac (37082367887500000000) (908543517321148709229) := rfl
  have hInt2 : 0 < (908543517321148709229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((44876765836 : Int)-1) * 908543517321148709229 < (37082367887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45138325917663608784 rfl
  have hInt4 : (37082367887500000000 : Int) * 1099511627776 ≤ (44876765836 : Int) * 908543517321148709229 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 863405191403485100444 rfl
  have hBridge5 : (rup q11EdgeS001G027082F00AtanRatio) = N3.frac (44876765836) 1099511627776 := root129_rup_cert (44876765836 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082F00AtanUp = N3.frac (11219191459) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44876765836 : Int) * 274877906944 = (11219191459 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G027082F00AtanRatio) = q11EdgeS001G027082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G027082F00AtanH0 : Rat := ((18065721830425953374386313851973842162138061997324230317448641432088430106532659036158194298068891718322447784589310289107 : Rat) / (7 * 2 ^ 400))
def q11EdgeS001G027082F00AtanH1 : Rat := ((14936982168703932362139933901180055220807490935676077914617362909117110508849821601886134812434687 : Rat) / (21 * 2 ^ 320))
def q11EdgeS001G027082F00AtanH2 : Rat := ((12353231728798757817600909711445305342978952945324491709233798484194889807 : Rat) / (35 * 2 ^ 240))
def q11EdgeS001G027082F00AtanH3 : Rat := ((1459610574573956806597345818117542070342635379301 : Rat) / (7 * 2 ^ 160))
def q11EdgeS001G027082F00AtanH4 : Rat := ((1207278063523148737503901 : Rat) / (9 * 2 ^ 80))
def q11EdgeS001G027082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082F00AtanP1 : Rat := ((2013924111809423247225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G027082F00AtanP2 : Rat := ((4055890328127374308835848677098263470200625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G027082F00AtanP3 : Rat := ((8168255326670352519467806058426598964573165603227761909724515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G027082F00AtanP4 : Rat := ((16450246353797180038502231392780293987139718840153883573223898371222119117377750390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G027082F00AtanP5 : Rat := ((33129547777117189104689281805033772045721563678007634691773310091751328108609086754353005507520199697265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G027082F00AtanP6 : Rat := ((66720395081678587351330223544913103645439996603799795188299876530614336542252089173159036475760867611693452155225579140869140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G027082F00AtanH6_exact : hsum (-q11EdgeS001G027082F00AtanDown ^ 2) 6 0 = q11EdgeS001G027082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G027082F00AtanDown = N3.frac (44876765835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44876765835 : Int) * (44876765835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2013924111809423247225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanDown) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F00AtanDown ^ 2) = (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanDown) := pow_two q11EdgeS001G027082F00AtanDown
  have hBridge8 : (q11EdgeS001G027082F00AtanDown ^ 2) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F00AtanDown ^ 2)) = N3.frac (-2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G027082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G027082F00AtanH5_exact : hsum (-q11EdgeS001G027082F00AtanDown ^ 2) 5 1 = q11EdgeS001G027082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G027082F00AtanDown = N3.frac (44876765835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44876765835 : Int) * (44876765835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2013924111809423247225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanDown) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F00AtanDown ^ 2) = (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanDown) := pow_two q11EdgeS001G027082F00AtanDown
  have hBridge8 : (q11EdgeS001G027082F00AtanDown ^ 2) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F00AtanDown ^ 2)) = N3.frac (-2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2013924111809423247225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F00AtanDown ^ 2)) * q11EdgeS001G027082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082F00AtanDown ^ 2)) * q11EdgeS001G027082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082F00AtanDown ^ 2)) * q11EdgeS001G027082F00AtanH6)) = q11EdgeS001G027082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F00AtanDown ^ 2) 5 0 q11EdgeS001G027082F00AtanH6 q11EdgeS001G027082F00AtanH5 q11EdgeS001G027082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_61669813ca4bd141 : q11EdgeS001G027082F00AtanH4 = N3.frac (1207278063523148737503901) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G027082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F00AtanH4_exact : hsum (-q11EdgeS001G027082F00AtanDown ^ 2) 4 2 = q11EdgeS001G027082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G027082F00AtanDown = N3.frac (44876765835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44876765835 : Int) * (44876765835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2013924111809423247225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanDown) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F00AtanDown ^ 2) = (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanDown) := pow_two q11EdgeS001G027082F00AtanDown
  have hBridge8 : (q11EdgeS001G027082F00AtanDown ^ 2) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F00AtanDown ^ 2)) = N3.frac (-2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F00AtanH4 = N3.frac (1207278063523148737503901) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_61669813ca4bd141
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2013924111809423247225 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-183084010164493022475 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F00AtanDown ^ 2)) * q11EdgeS001G027082F00AtanH5) = N3.frac (-183084010164493022475) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-183084010164493022475 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1207278063523148737503901 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082F00AtanDown ^ 2)) * q11EdgeS001G027082F00AtanH5)) = N3.frac (1207278063523148737503901) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1207278063523148737503901 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1207278063523148737503901 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082F00AtanDown ^ 2)) * q11EdgeS001G027082F00AtanH5)) = q11EdgeS001G027082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F00AtanDown ^ 2) 4 1 q11EdgeS001G027082F00AtanH5 q11EdgeS001G027082F00AtanH4 q11EdgeS001G027082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9f3200605c60a0fd : q11EdgeS001G027082F00AtanH3 = N3.frac (1459610574573956806597345818117542070342635379301) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G027082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F00AtanH3_exact : hsum (-q11EdgeS001G027082F00AtanDown ^ 2) 3 3 = q11EdgeS001G027082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G027082F00AtanDown = N3.frac (44876765835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44876765835 : Int) * (44876765835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2013924111809423247225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanDown) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F00AtanDown ^ 2) = (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanDown) := pow_two q11EdgeS001G027082F00AtanDown
  have hBridge8 : (q11EdgeS001G027082F00AtanDown ^ 2) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F00AtanDown ^ 2)) = N3.frac (-2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F00AtanH3 = N3.frac (1459610574573956806597345818117542070342635379301) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f3200605c60a0fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F00AtanH4 = N3.frac (1207278063523148737503901) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_61669813ca4bd141
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2013924111809423247225 : Int) * (1207278063523148737503901 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-270151822420873086619859228391564187613880525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F00AtanDown ^ 2)) * q11EdgeS001G027082F00AtanH4) = N3.frac (-270151822420873086619859228391564187613880525) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-270151822420873086619859228391564187613880525 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1459610574573956806597345818117542070342635379301 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082F00AtanDown ^ 2)) * q11EdgeS001G027082F00AtanH4)) = N3.frac (1459610574573956806597345818117542070342635379301) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1459610574573956806597345818117542070342635379301 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1459610574573956806597345818117542070342635379301 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082F00AtanDown ^ 2)) * q11EdgeS001G027082F00AtanH4)) = q11EdgeS001G027082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F00AtanDown ^ 2) 3 2 q11EdgeS001G027082F00AtanH4 q11EdgeS001G027082F00AtanH3 q11EdgeS001G027082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_44fbc128a159f947 : q11EdgeS001G027082F00AtanH2 = N3.frac (12353231728798757817600909711445305342978952945324491709233798484194889807) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G027082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F00AtanH2_exact : hsum (-q11EdgeS001G027082F00AtanDown ^ 2) 2 4 = q11EdgeS001G027082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G027082F00AtanDown = N3.frac (44876765835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44876765835 : Int) * (44876765835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2013924111809423247225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanDown) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F00AtanDown ^ 2) = (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanDown) := pow_two q11EdgeS001G027082F00AtanDown
  have hBridge8 : (q11EdgeS001G027082F00AtanDown ^ 2) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F00AtanDown ^ 2)) = N3.frac (-2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F00AtanH2 = N3.frac (12353231728798757817600909711445305342978952945324491709233798484194889807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_44fbc128a159f947
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F00AtanH3 = N3.frac (1459610574573956806597345818117542070342635379301) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f3200605c60a0fd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-2013924111809423247225 : Int) * (1459610574573956806597345818117542070342635379301 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-2939544929986497896434558751024853562686866560968199523488984970689725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F00AtanDown ^ 2)) * q11EdgeS001G027082F00AtanH3) = N3.frac (-2939544929986497896434558751024853562686866560968199523488984970689725) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-2939544929986497896434558751024853562686866560968199523488984970689725 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12353231728798757817600909711445305342978952945324491709233798484194889807 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082F00AtanDown ^ 2)) * q11EdgeS001G027082F00AtanH3)) = N3.frac (12353231728798757817600909711445305342978952945324491709233798484194889807) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12353231728798757817600909711445305342978952945324491709233798484194889807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12353231728798757817600909711445305342978952945324491709233798484194889807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082F00AtanDown ^ 2)) * q11EdgeS001G027082F00AtanH3)) = q11EdgeS001G027082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F00AtanDown ^ 2) 2 3 q11EdgeS001G027082F00AtanH3 q11EdgeS001G027082F00AtanH2 q11EdgeS001G027082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2f4af1f52b90159d : q11EdgeS001G027082F00AtanH1 = N3.frac (14936982168703932362139933901180055220807490935676077914617362909117110508849821601886134812434687) (((21 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G027082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F00AtanH1_exact : hsum (-q11EdgeS001G027082F00AtanDown ^ 2) 1 5 = q11EdgeS001G027082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G027082F00AtanDown = N3.frac (44876765835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44876765835 : Int) * (44876765835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2013924111809423247225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanDown) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F00AtanDown ^ 2) = (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanDown) := pow_two q11EdgeS001G027082F00AtanDown
  have hBridge8 : (q11EdgeS001G027082F00AtanDown ^ 2) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F00AtanDown ^ 2)) = N3.frac (-2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F00AtanH1 = N3.frac (14936982168703932362139933901180055220807490935676077914617362909117110508849821601886134812434687) (((21 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f4af1f52b90159d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F00AtanH2 = N3.frac (12353231728798757817600909711445305342978952945324491709233798484194889807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_44fbc128a159f947
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((7 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-2013924111809423247225 : Int) * (12353231728798757817600909711445305342978952945324491709233798484194889807 : Int) * (((7 * 2 ^ 320 : Nat) : Int) : Int) = (-4975694247479404875072680668936527137146906940163825003976115212809190538220749424866598707115 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F00AtanDown ^ 2)) * q11EdgeS001G027082F00AtanH2) = N3.frac (-4975694247479404875072680668936527137146906940163825003976115212809190538220749424866598707115) (((7 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 320 : Nat) : Int) + (-4975694247479404875072680668936527137146906940163825003976115212809190538220749424866598707115 : Int) * 3) * (((21 * 2 ^ 320 : Nat) : Int) : Int) = (14936982168703932362139933901180055220807490935676077914617362909117110508849821601886134812434687 : Int) * 3 * ((7 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082F00AtanDown ^ 2)) * q11EdgeS001G027082F00AtanH2)) = N3.frac (14936982168703932362139933901180055220807490935676077914617362909117110508849821601886134812434687) (((21 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt31 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt32 : (14936982168703932362139933901180055220807490935676077914617362909117110508849821601886134812434687 : Int) * ((21 * 2 ^ 320 : Nat) : Int) = (14936982168703932362139933901180055220807490935676077914617362909117110508849821601886134812434687 : Int) * ((21 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082F00AtanDown ^ 2)) * q11EdgeS001G027082F00AtanH2)) = q11EdgeS001G027082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F00AtanDown ^ 2) 1 4 q11EdgeS001G027082F00AtanH2 q11EdgeS001G027082F00AtanH1 q11EdgeS001G027082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c2638178e8c4917c : q11EdgeS001G027082F00AtanH0 = N3.frac (18065721830425953374386313851973842162138061997324230317448641432088430106532659036158194298068891718322447784589310289107) (((7 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G027082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F00AtanH0_exact : hsum (-q11EdgeS001G027082F00AtanDown ^ 2) 0 6 = q11EdgeS001G027082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G027082F00AtanDown = N3.frac (44876765835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44876765835 : Int) * (44876765835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2013924111809423247225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanDown) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082F00AtanDown ^ 2) = (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanDown) := pow_two q11EdgeS001G027082F00AtanDown
  have hBridge8 : (q11EdgeS001G027082F00AtanDown ^ 2) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082F00AtanDown ^ 2)) = N3.frac (-2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082F00AtanH0 = N3.frac (18065721830425953374386313851973842162138061997324230317448641432088430106532659036158194298068891718322447784589310289107) (((7 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c2638178e8c4917c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082F00AtanH1 = N3.frac (14936982168703932362139933901180055220807490935676077914617362909117110508849821601886134812434687) (((21 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f4af1f52b90159d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt22 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-2013924111809423247225 : Int) * (14936982168703932362139933901180055220807490935676077914617362909117110508849821601886134812434687 : Int) * (((7 * 2 ^ 400 : Nat) : Int) : Int) = (-10027316182406753205120352047240958169878552480334272365974063696103247585229326249323174892073101728874419219922164525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((21 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082F00AtanDown ^ 2)) * q11EdgeS001G027082F00AtanH1) = N3.frac (-10027316182406753205120352047240958169878552480334272365974063696103247585229326249323174892073101728874419219922164525) (((7 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 400 : Nat) : Int) + (-10027316182406753205120352047240958169878552480334272365974063696103247585229326249323174892073101728874419219922164525 : Int) * 1) * (((7 * 2 ^ 400 : Nat) : Int) : Int) = (18065721830425953374386313851973842162138061997324230317448641432088430106532659036158194298068891718322447784589310289107 : Int) * 1 * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082F00AtanDown ^ 2)) * q11EdgeS001G027082F00AtanH1)) = N3.frac (18065721830425953374386313851973842162138061997324230317448641432088430106532659036158194298068891718322447784589310289107) (((7 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (18065721830425953374386313851973842162138061997324230317448641432088430106532659036158194298068891718322447784589310289107 : Int) * ((7 * 2 ^ 400 : Nat) : Int) = (18065721830425953374386313851973842162138061997324230317448641432088430106532659036158194298068891718322447784589310289107 : Int) * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082F00AtanDown ^ 2)) * q11EdgeS001G027082F00AtanH1)) = q11EdgeS001G027082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082F00AtanDown ^ 2) 0 5 q11EdgeS001G027082F00AtanH1 q11EdgeS001G027082F00AtanH0 q11EdgeS001G027082F00AtanH1_exact hBridge33
theorem q11EdgeS001G027082F00AtanP0_exact : (q11EdgeS001G027082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G027082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G027082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_575aab21588d4950 : q11EdgeS001G027082F00AtanP1 = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G027082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F00AtanP1_exact : (q11EdgeS001G027082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G027082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G027082F00AtanP1 = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_575aab21588d4950
  have hBridge2 : q11EdgeS001G027082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082F00AtanDown = N3.frac (44876765835) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44876765835 : Int) * (44876765835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2013924111809423247225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanDown) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F00AtanDown ^ 2) = (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanDown) := pow_two q11EdgeS001G027082F00AtanDown
  have hBridge10 : (q11EdgeS001G027082F00AtanDown ^ 2) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2013924111809423247225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2013924111809423247225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F00AtanP0 * (q11EdgeS001G027082F00AtanDown ^ 2)) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2013924111809423247225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2013924111809423247225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F00AtanP0 * (q11EdgeS001G027082F00AtanDown ^ 2)) = q11EdgeS001G027082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F00AtanDown ^ 2) 0 q11EdgeS001G027082F00AtanP0 q11EdgeS001G027082F00AtanP1 q11EdgeS001G027082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9f095c6298715eb0 : q11EdgeS001G027082F00AtanP2 = N3.frac (4055890328127374308835848677098263470200625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G027082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F00AtanP2_exact : (q11EdgeS001G027082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G027082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G027082F00AtanP2 = N3.frac (4055890328127374308835848677098263470200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f095c6298715eb0
  have hBridge2 : q11EdgeS001G027082F00AtanP1 = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_575aab21588d4950
  have hBridge3 : q11EdgeS001G027082F00AtanDown = N3.frac (44876765835) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44876765835 : Int) * (44876765835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2013924111809423247225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanDown) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F00AtanDown ^ 2) = (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanDown) := pow_two q11EdgeS001G027082F00AtanDown
  have hBridge10 : (q11EdgeS001G027082F00AtanDown ^ 2) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2013924111809423247225 : Int) * (2013924111809423247225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4055890328127374308835848677098263470200625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F00AtanP1 * (q11EdgeS001G027082F00AtanDown ^ 2)) = N3.frac (4055890328127374308835848677098263470200625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4055890328127374308835848677098263470200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4055890328127374308835848677098263470200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F00AtanP1 * (q11EdgeS001G027082F00AtanDown ^ 2)) = q11EdgeS001G027082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F00AtanDown ^ 2) 1 q11EdgeS001G027082F00AtanP1 q11EdgeS001G027082F00AtanP2 q11EdgeS001G027082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_80eed18eeca9e18e : q11EdgeS001G027082F00AtanP3 = N3.frac (8168255326670352519467806058426598964573165603227761909724515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G027082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F00AtanP3_exact : (q11EdgeS001G027082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G027082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G027082F00AtanP3 = N3.frac (8168255326670352519467806058426598964573165603227761909724515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_80eed18eeca9e18e
  have hBridge2 : q11EdgeS001G027082F00AtanP2 = N3.frac (4055890328127374308835848677098263470200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f095c6298715eb0
  have hBridge3 : q11EdgeS001G027082F00AtanDown = N3.frac (44876765835) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44876765835 : Int) * (44876765835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2013924111809423247225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanDown) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F00AtanDown ^ 2) = (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanDown) := pow_two q11EdgeS001G027082F00AtanDown
  have hBridge10 : (q11EdgeS001G027082F00AtanDown ^ 2) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4055890328127374308835848677098263470200625 : Int) * (2013924111809423247225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8168255326670352519467806058426598964573165603227761909724515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F00AtanP2 * (q11EdgeS001G027082F00AtanDown ^ 2)) = N3.frac (8168255326670352519467806058426598964573165603227761909724515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8168255326670352519467806058426598964573165603227761909724515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8168255326670352519467806058426598964573165603227761909724515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F00AtanP2 * (q11EdgeS001G027082F00AtanDown ^ 2)) = q11EdgeS001G027082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F00AtanDown ^ 2) 2 q11EdgeS001G027082F00AtanP2 q11EdgeS001G027082F00AtanP3 q11EdgeS001G027082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4389786f15d699f8 : q11EdgeS001G027082F00AtanP4 = N3.frac (16450246353797180038502231392780293987139718840153883573223898371222119117377750390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G027082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F00AtanP4_exact : (q11EdgeS001G027082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G027082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G027082F00AtanP4 = N3.frac (16450246353797180038502231392780293987139718840153883573223898371222119117377750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4389786f15d699f8
  have hBridge2 : q11EdgeS001G027082F00AtanP3 = N3.frac (8168255326670352519467806058426598964573165603227761909724515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_80eed18eeca9e18e
  have hBridge3 : q11EdgeS001G027082F00AtanDown = N3.frac (44876765835) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44876765835 : Int) * (44876765835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2013924111809423247225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanDown) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F00AtanDown ^ 2) = (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanDown) := pow_two q11EdgeS001G027082F00AtanDown
  have hBridge10 : (q11EdgeS001G027082F00AtanDown ^ 2) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8168255326670352519467806058426598964573165603227761909724515625 : Int) * (2013924111809423247225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (16450246353797180038502231392780293987139718840153883573223898371222119117377750390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F00AtanP3 * (q11EdgeS001G027082F00AtanDown ^ 2)) = N3.frac (16450246353797180038502231392780293987139718840153883573223898371222119117377750390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16450246353797180038502231392780293987139718840153883573223898371222119117377750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (16450246353797180038502231392780293987139718840153883573223898371222119117377750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F00AtanP3 * (q11EdgeS001G027082F00AtanDown ^ 2)) = q11EdgeS001G027082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F00AtanDown ^ 2) 3 q11EdgeS001G027082F00AtanP3 q11EdgeS001G027082F00AtanP4 q11EdgeS001G027082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e7e3771d0532be8e : q11EdgeS001G027082F00AtanP5 = N3.frac (33129547777117189104689281805033772045721563678007634691773310091751328108609086754353005507520199697265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G027082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F00AtanP5_exact : (q11EdgeS001G027082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G027082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G027082F00AtanP5 = N3.frac (33129547777117189104689281805033772045721563678007634691773310091751328108609086754353005507520199697265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e7e3771d0532be8e
  have hBridge2 : q11EdgeS001G027082F00AtanP4 = N3.frac (16450246353797180038502231392780293987139718840153883573223898371222119117377750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4389786f15d699f8
  have hBridge3 : q11EdgeS001G027082F00AtanDown = N3.frac (44876765835) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44876765835 : Int) * (44876765835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2013924111809423247225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanDown) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F00AtanDown ^ 2) = (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanDown) := pow_two q11EdgeS001G027082F00AtanDown
  have hBridge10 : (q11EdgeS001G027082F00AtanDown ^ 2) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16450246353797180038502231392780293987139718840153883573223898371222119117377750390625 : Int) * (2013924111809423247225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (33129547777117189104689281805033772045721563678007634691773310091751328108609086754353005507520199697265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F00AtanP4 * (q11EdgeS001G027082F00AtanDown ^ 2)) = N3.frac (33129547777117189104689281805033772045721563678007634691773310091751328108609086754353005507520199697265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33129547777117189104689281805033772045721563678007634691773310091751328108609086754353005507520199697265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (33129547777117189104689281805033772045721563678007634691773310091751328108609086754353005507520199697265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F00AtanP4 * (q11EdgeS001G027082F00AtanDown ^ 2)) = q11EdgeS001G027082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F00AtanDown ^ 2) 4 q11EdgeS001G027082F00AtanP4 q11EdgeS001G027082F00AtanP5 q11EdgeS001G027082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bb17d067844d8149 : q11EdgeS001G027082F00AtanP6 = N3.frac (66720395081678587351330223544913103645439996603799795188299876530614336542252089173159036475760867611693452155225579140869140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G027082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F00AtanP6_exact : (q11EdgeS001G027082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G027082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G027082F00AtanP6 = N3.frac (66720395081678587351330223544913103645439996603799795188299876530614336542252089173159036475760867611693452155225579140869140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bb17d067844d8149
  have hBridge2 : q11EdgeS001G027082F00AtanP5 = N3.frac (33129547777117189104689281805033772045721563678007634691773310091751328108609086754353005507520199697265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e7e3771d0532be8e
  have hBridge3 : q11EdgeS001G027082F00AtanDown = N3.frac (44876765835) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44876765835 : Int) * (44876765835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2013924111809423247225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanDown) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082F00AtanDown ^ 2) = (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanDown) := pow_two q11EdgeS001G027082F00AtanDown
  have hBridge10 : (q11EdgeS001G027082F00AtanDown ^ 2) = N3.frac (2013924111809423247225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33129547777117189104689281805033772045721563678007634691773310091751328108609086754353005507520199697265625 : Int) * (2013924111809423247225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (66720395081678587351330223544913103645439996603799795188299876530614336542252089173159036475760867611693452155225579140869140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082F00AtanP5 * (q11EdgeS001G027082F00AtanDown ^ 2)) = N3.frac (66720395081678587351330223544913103645439996603799795188299876530614336542252089173159036475760867611693452155225579140869140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66720395081678587351330223544913103645439996603799795188299876530614336542252089173159036475760867611693452155225579140869140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (66720395081678587351330223544913103645439996603799795188299876530614336542252089173159036475760867611693452155225579140869140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082F00AtanP5 * (q11EdgeS001G027082F00AtanDown ^ 2)) = q11EdgeS001G027082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082F00AtanDown ^ 2) 5 q11EdgeS001G027082F00AtanP5 q11EdgeS001G027082F00AtanP6 q11EdgeS001G027082F00AtanP5_exact hBridge19
def q11EdgeS001G027082F00AtanSeries : QI := ⟨((12741479946424516893811698651158695375021417916248736082167972919283338107965100283650620672205483484530629253547170163245150412705568279280468658208697963235 : Rat) / (91 * 2 ^ 520)), ((12741479946708596053809191595202880009121946499037623921223423597858382909699115183416304399443859590996962882839931943706837057808735458965912523052918025501 : Rat) / (91 * 2 ^ 520))⟩
def q11EdgeS001G027082F00AtanShifted : QI := ⟨((12741479946424516893811698651158695375021417916248736082167972919283338107965100283650620672205483484530629253547170163245150412705568279280468658208697963235 : Rat) / (91 * 2 ^ 520)), ((12741479946708596053809191595202880009121946499037623921223423597858382909699115183416304399443859590996962882839931943706837057808735458965912523052918025501 : Rat) / (91 * 2 ^ 520))⟩
def q11EdgeS001G027082F00AtanPositive : QI := ⟨((45575530263920251334180312817448405047949782459372937439934277337737182176062596481991034849615551784242078948352212954262650760435569910482515614278636703891752884976656243 : Rat) / (8678436279296875 * 2 ^ 520)), ((45575530263947343234200839170495194059357530778481891373267125620489948478397501661656637991539584268136829156972593612576308669442139684622767643422366447728476269017129101 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS001G027082F00AtanValue : QI := ⟨((841128477609 : Rat) / 549755813888), ((420564238805 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_fe5430932d787a7a : q11EdgeS001G027082F00AtanSeries.lo = N3.frac (12741479946424516893811698651158695375021417916248736082167972919283338107965100283650620672205483484530629253547170163245150412705568279280468658208697963235) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e5df294bd4bee55 : q11EdgeS001G027082F00AtanSeries.hi = N3.frac (12741479946708596053809191595202880009121946499037623921223423597858382909699115183416304399443859590996962882839931943706837057808735458965912523052918025501) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F00AtanSeries_exact : atser q11EdgeS001G027082F00AtanRatio = q11EdgeS001G027082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G027082F00AtanRatio q11EdgeS001G027082F00AtanDown q11EdgeS001G027082F00AtanUp q11EdgeS001G027082F00AtanH0 q11EdgeS001G027082F00AtanP6 q11EdgeS001G027082F00AtanSeries
    q11EdgeS001G027082F00AtanDown_exact q11EdgeS001G027082F00AtanUp_exact q11EdgeS001G027082F00AtanH0_exact q11EdgeS001G027082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F00AtanDown = N3.frac (44876765835) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G027082F00AtanUp = N3.frac (11219191459) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G027082F00AtanH0 = N3.frac (18065721830425953374386313851973842162138061997324230317448641432088430106532659036158194298068891718322447784589310289107) (((7 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c2638178e8c4917c
  have hBridge7 : q11EdgeS001G027082F00AtanP6 = N3.frac (66720395081678587351330223544913103645439996603799795188299876530614336542252089173159036475760867611693452155225579140869140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bb17d067844d8149
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (44876765835 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44876765835 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G027082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt14 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt15 : (44876765835 : Int) * (18065721830425953374386313851973842162138061997324230317448641432088430106532659036158194298068891718322447784589310289107 : Int) * (((7 * 2 ^ 440 : Nat) : Int) : Int) = (810731168224273087888962693563846967255519911194631880527750396186711532903630243345568083530869846341127268253028999488410990259345 : Int) * 1099511627776 * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanH0) = N3.frac (810731168224273087888962693563846967255519911194631880527750396186711532903630243345568083530869846341127268253028999488410990259345) (((7 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (44876765835 : Int) * (66720395081678587351330223544913103645439996603799795188299876530614336542252089173159036475760867611693452155225579140869140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2994195546499175663299239317783268957719495593131918679886293290823791789700530589363396847136944109266402760172834386707044902205810546875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanP6) = N3.frac (2994195546499175663299239317783268957719495593131918679886293290823791789700530589363396847136944109266402760172834386707044902205810546875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2994195546499175663299239317783268957719495593131918679886293290823791789700530589363396847136944109266402760172834386707044902205810546875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2994195546499175663299239317783268957719495593131918679886293290823791789700530589363396847136944109266402760172834386707044902205810546875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanP6) / (13 : Rat)) = N3.frac (2994195546499175663299239317783268957719495593131918679886293290823791789700530589363396847136944109266402760172834386707044902205810546875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt32 : ((810731168224273087888962693563846967255519911194631880527750396186711532903630243345568083530869846341127268253028999488410990259345 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2994195546499175663299239317783268957719495593131918679886293290823791789700530589363396847136944109266402760172834386707044902205810546875 : Int) * ((7 * 2 ^ 440 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (12741479946424516893811698651158695375021417916248736082167972919283338107965100283650620672205483484530629253547170163245150412705568279280468658208697963235 : Int) * ((7 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanH0) - ((q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanP6) / (13 : Rat))) = N3.frac (12741479946424516893811698651158695375021417916248736082167972919283338107965100283650620672205483484530629253547170163245150412705568279280468658208697963235) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt37 : ((810731168224273087888962693563846967255519911194631880527750396186711532903630243345568083530869846341127268253028999488410990259345 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2994195546499175663299239317783268957719495593131918679886293290823791789700530589363396847136944109266402760172834386707044902205810546875 : Int) * ((7 * 2 ^ 440 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (12741479946424516935730436302147154661210768365214501490240911223130199626373206355183705728012911735618185113464387692974789055125249693179097289090045619485 : Int) * ((7 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanH0) + ((q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanP6) / (13 : Rat))) = N3.frac (12741479946424516935730436302147154661210768365214501490240911223130199626373206355183705728012911735618185113464387692974789055125249693179097289090045619485) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11219191459 : Int) * 1099511627776 - (44876765835 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G027082F00AtanUp - q11EdgeS001G027082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt47 : ((12741479946424516935730436302147154661210768365214501490240911223130199626373206355183705728012911735618185113464387692974789055125249693179097289090045619485 : Int) * 1099511627776 + (1 : Int) * ((91 * 2 ^ 520 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (12741479946708596053809191595202880009121946499037623921223423597858382909699115183416304399443859590996962882839931943706837057808735458965912523052918025501 : Int) * ((91 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanH0) + ((q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G027082F00AtanUp - q11EdgeS001G027082F00AtanDown)) = N3.frac (12741479946708596053809191595202880009121946499037623921223423597858382909699115183416304399443859590996962882839931943706837057808735458965912523052918025501) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G027082F00AtanSeries.lo = N3.frac (12741479946424516893811698651158695375021417916248736082167972919283338107965100283650620672205483484530629253547170163245150412705568279280468658208697963235) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe5430932d787a7a
  have hBridge52 : q11EdgeS001G027082F00AtanSeries.hi = N3.frac (12741479946708596053809191595202880009121946499037623921223423597858382909699115183416304399443859590996962882839931943706837057808735458965912523052918025501) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e5df294bd4bee55
  have hInt53 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt54 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt55 : (12741479946424516893811698651158695375021417916248736082167972919283338107965100283650620672205483484530629253547170163245150412705568279280468658208697963235 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (12741479946424516893811698651158695375021417916248736082167972919283338107965100283650620672205483484530629253547170163245150412705568279280468658208697963235 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanH0) - ((q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanP6) / (13 : Rat))) = q11EdgeS001G027082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt58 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt59 : (12741479946708596053809191595202880009121946499037623921223423597858382909699115183416304399443859590996962882839931943706837057808735458965912523052918025501 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (12741479946708596053809191595202880009121946499037623921223423597858382909699115183416304399443859590996962882839931943706837057808735458965912523052918025501 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanH0) + ((q11EdgeS001G027082F00AtanDown * q11EdgeS001G027082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G027082F00AtanUp - q11EdgeS001G027082F00AtanDown)) = q11EdgeS001G027082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e2f3d096bda1b49f : q11EdgeS001G027082F00AtanShifted.lo = N3.frac (12741479946424516893811698651158695375021417916248736082167972919283338107965100283650620672205483484530629253547170163245150412705568279280468658208697963235) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9174b7ea3e4cff3 : q11EdgeS001G027082F00AtanShifted.hi = N3.frac (12741479946708596053809191595202880009121946499037623921223423597858382909699115183416304399443859590996962882839931943706837057808735458965912523052918025501) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F00AtanShifted_exact : atanS q11EdgeS001G027082F00AtanReduced = q11EdgeS001G027082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G027082F00AtanReduced q11EdgeS001G027082F00AtanRatio q11EdgeS001G027082F00AtanIndex q11EdgeS001G027082F00AtanSeries q11EdgeS001G027082F00AtanShifted
    q11EdgeS001G027082F00AtanIndex_exact q11EdgeS001G027082F00AtanRatio_exact q11EdgeS001G027082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F00AtanSeries.lo = N3.frac (12741479946424516893811698651158695375021417916248736082167972919283338107965100283650620672205483484530629253547170163245150412705568279280468658208697963235) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe5430932d787a7a
  have hBridge5 : q11EdgeS001G027082F00AtanSeries.hi = N3.frac (12741479946708596053809191595202880009121946499037623921223423597858382909699115183416304399443859590996962882839931943706837057808735458965912523052918025501) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e5df294bd4bee55
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt8 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt9 : ((0 : Int) * ((91 * 2 ^ 520 : Nat) : Int) + (12741479946424516893811698651158695375021417916248736082167972919283338107965100283650620672205483484530629253547170163245150412705568279280468658208697963235 : Int) * 1) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (12741479946424516893811698651158695375021417916248736082167972919283338107965100283650620672205483484530629253547170163245150412705568279280468658208697963235 : Int) * 1 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G027082F00AtanSeries.lo) = N3.frac (12741479946424516893811698651158695375021417916248736082167972919283338107965100283650620672205483484530629253547170163245150412705568279280468658208697963235) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt13 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt14 : ((0 : Int) * ((91 * 2 ^ 520 : Nat) : Int) + (12741479946708596053809191595202880009121946499037623921223423597858382909699115183416304399443859590996962882839931943706837057808735458965912523052918025501 : Int) * 1) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (12741479946708596053809191595202880009121946499037623921223423597858382909699115183416304399443859590996962882839931943706837057808735458965912523052918025501 : Int) * 1 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G027082F00AtanSeries.hi) = N3.frac (12741479946708596053809191595202880009121946499037623921223423597858382909699115183416304399443859590996962882839931943706837057808735458965912523052918025501) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G027082F00AtanShifted.lo = N3.frac (12741479946424516893811698651158695375021417916248736082167972919283338107965100283650620672205483484530629253547170163245150412705568279280468658208697963235) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2f3d096bda1b49f
  have hBridge17 : q11EdgeS001G027082F00AtanShifted.hi = N3.frac (12741479946708596053809191595202880009121946499037623921223423597858382909699115183416304399443859590996962882839931943706837057808735458965912523052918025501) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9174b7ea3e4cff3
  have hInt18 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt19 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt20 : (12741479946424516893811698651158695375021417916248736082167972919283338107965100283650620672205483484530629253547170163245150412705568279280468658208697963235 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (12741479946424516893811698651158695375021417916248736082167972919283338107965100283650620672205483484530629253547170163245150412705568279280468658208697963235 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G027082F00AtanSeries.lo) = q11EdgeS001G027082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt23 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt24 : (12741479946708596053809191595202880009121946499037623921223423597858382909699115183416304399443859590996962882839931943706837057808735458965912523052918025501 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (12741479946708596053809191595202880009121946499037623921223423597858382909699115183416304399443859590996962882839931943706837057808735458965912523052918025501 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G027082F00AtanSeries.hi) = q11EdgeS001G027082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G027082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9cef674e176a4619 : q11EdgeS001G027082F00AtanPositive.lo = N3.frac (45575530263920251334180312817448405047949782459372937439934277337737182176062596481991034849615551784242078948352212954262650760435569910482515614278636703891752884976656243) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b17083e4c39fea14 : q11EdgeS001G027082F00AtanPositive.hi = N3.frac (45575530263947343234200839170495194059357530778481891373267125620489948478397501661656637991539584268136829156972593612576308669442139684622767643422366447728476269017129101) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G027082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082F00AtanPositive_exact : atanP q11EdgeS001G027082F00AtanMagnitude = q11EdgeS001G027082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G027082F00AtanMagnitude q11EdgeS001G027082F00AtanReduced q11EdgeS001G027082F00AtanShifted q11EdgeS001G027082F00AtanPositive
    q11EdgeS001G027082F00AtanReduced_exact q11EdgeS001G027082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F00AtanMagnitude = N3.frac (908543517321148709229) (37082367887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt7 : (1 : Int) * 37082367887500000000 < (908543517321148709229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 871461149433648709228 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G027082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G027082F00AtanShifted.lo = N3.frac (12741479946424516893811698651158695375021417916248736082167972919283338107965100283650620672205483484530629253547170163245150412705568279280468658208697963235) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2f3d096bda1b49f
  have hBridge24 : q11EdgeS001G027082F00AtanShifted.hi = N3.frac (12741479946708596053809191595202880009121946499037623921223423597858382909699115183416304399443859590996962882839931943706837057808735458965912523052918025501) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9174b7ea3e4cff3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((91 * 2 ^ 520 : Nat) : Int) - (12741479946708596053809191595202880009121946499037623921223423597858382909699115183416304399443859590996962882839931943706837057808735458965912523052918025501 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (45575530263920251334180312817448405047949782459372937439934277337737182176062596481991034849615551784242078948352212954262650760435569910482515614278636703891752884976656243 : Int) * 100000000000000000000 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082F00AtanShifted.hi) = N3.frac (45575530263920251334180312817448405047949782459372937439934277337737182176062596481991034849615551784242078948352212954262650760435569910482515614278636703891752884976656243) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((91 * 2 ^ 520 : Nat) : Int) - (12741479946424516893811698651158695375021417916248736082167972919283338107965100283650620672205483484530629253547170163245150412705568279280468658208697963235 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (45575530263947343234200839170495194059357530778481891373267125620489948478397501661656637991539584268136829156972593612576308669442139684622767643422366447728476269017129101 : Int) * 200000000000000000000 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082F00AtanShifted.lo) = N3.frac (45575530263947343234200839170495194059357530778481891373267125620489948478397501661656637991539584268136829156972593612576308669442139684622767643422366447728476269017129101) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G027082F00AtanPositive.lo = N3.frac (45575530263920251334180312817448405047949782459372937439934277337737182176062596481991034849615551784242078948352212954262650760435569910482515614278636703891752884976656243) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9cef674e176a4619
  have hBridge46 : q11EdgeS001G027082F00AtanPositive.hi = N3.frac (45575530263947343234200839170495194059357530778481891373267125620489948478397501661656637991539584268136829156972593612576308669442139684622767643422366447728476269017129101) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b17083e4c39fea14
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (45575530263920251334180312817448405047949782459372937439934277337737182176062596481991034849615551784242078948352212954262650760435569910482515614278636703891752884976656243 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (45575530263920251334180312817448405047949782459372937439934277337737182176062596481991034849615551784242078948352212954262650760435569910482515614278636703891752884976656243 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082F00AtanShifted.hi) = q11EdgeS001G027082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (45575530263947343234200839170495194059357530778481891373267125620489948478397501661656637991539584268136829156972593612576308669442139684622767643422366447728476269017129101 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (45575530263947343234200839170495194059357530778481891373267125620489948478397501661656637991539584268136829156972593612576308669442139684622767643422366447728476269017129101 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082F00AtanShifted.lo) = q11EdgeS001G027082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G027082F00AtanValue_exact : atanI q11EdgeS001G027082F00AtanArgument = q11EdgeS001G027082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G027082F00AtanArgument q11EdgeS001G027082F00AtanMagnitude q11EdgeS001G027082F00AtanPositive q11EdgeS001G027082F00AtanValue
    q11EdgeS001G027082F00AtanMagnitude_exact q11EdgeS001G027082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F00AtanArgument = N3.frac (908543517321148709229) (37082367887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37082367887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082367887499999999 rfl
  have hInt7 : (0 : Int) * 37082367887500000000 ≤ (908543517321148709229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908543517321148709229 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G027082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082F00AtanPositive.lo = N3.frac (45575530263920251334180312817448405047949782459372937439934277337737182176062596481991034849615551784242078948352212954262650760435569910482515614278636703891752884976656243) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9cef674e176a4619
  have hBridge10 : q11EdgeS001G027082F00AtanPositive.hi = N3.frac (45575530263947343234200839170495194059357530778481891373267125620489948478397501661656637991539584268136829156972593612576308669442139684622767643422366447728476269017129101) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b17083e4c39fea14
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1682256955218 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (45575530263920251334180312817448405047949782459372937439934277337737182176062596481991034849615551784242078948352212954262650760435569910482515614278636703891752884976656243 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2394675234077036948018849705846732060335200107231954228889163580837398453836448737533506162822513987782960957365956312984187727627432825699100284628419862627401502522605568 rfl
  have hInt13 : (45575530263920251334180312817448405047949782459372937439934277337737182176062596481991034849615551784242078948352212954262650760435569910482515614278636703891752884976656243 : Int) * 1099511627776 < ((1682256955218 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27393179297777854069101176535284420224836242511759935355408787868837419093446089711904251677343213842290107868194840333199689306940124251086189316434901737372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS001G027082F00AtanPositive.lo) = N3.frac (1682256955218) 1099511627776 := root129_rdn_cert (1682256955218 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1682256955220 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (45575530263947343234200839170495194059357530778481891373267125620489948478397501661656637991539584268136829156972593612576308669442139684622767643422366447728476269017129101 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2394679793335724181678666487678767377577582623637864824531595378334724503294956221808653223674092298820217003001634371430334136129055235623092793308329815210893466849509375 rfl
  have hInt17 : (45575530263947343234200839170495194059357530778481891373267125620489948478397501661656637991539584268136829156972593612576308669442139684622767643422366447728476269017129101 : Int) * 1099511627776 ≤ (1682256955220 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27393174738519166835441359753452384907593859995354024759766356071340093043987582227629104616491635531252851822559162274753542898438501841162196807754991784789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS001G027082F00AtanPositive.hi) = N3.frac (1682256955220) 1099511627776 := root129_rup_cert (1682256955220 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G027082F00AtanValue.lo = N3.frac (841128477609) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G027082F00AtanValue.hi = N3.frac (420564238805) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1682256955218 : Int) * 549755813888 = (841128477609 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G027082F00AtanPositive.lo) = q11EdgeS001G027082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1682256955220 : Int) * 274877906944 = (420564238805 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G027082F00AtanPositive.hi) = q11EdgeS001G027082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G027082F00 : EV := ⟨⟨((407554391205 : Rat) / 1099511627776), ((407554391209 : Rat) / 1099511627776)⟩, ⟨((2342815278203 : Rat) / 2199023255552), ((2342815278205 : Rat) / 2199023255552)⟩, ⟨((841128477609 : Rat) / 549755813888), ((420564238805 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G027082F00AtU_exact : edge q11EdgeS001G027082F00U q11EdgeS001G027082Y = q11EdgeS001G027082F00 := by
  refine q11Edge082_exact q11EdgeS001G027082F00U q11EdgeS001G027082Y q11EdgeS001G027082F00LogArgument q11EdgeS001G027082F00AtanArgument q11EdgeS001G027082F00LogValue q11EdgeS001G027082F00AtanValue q11EdgeS001G027082F00
    q11EdgeS001G027082F00LogArgument_exact q11EdgeS001G027082F00AtanArgument_exact q11EdgeS001G027082F00LogValue_exact q11EdgeS001G027082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082F00U = N3.frac (908543517321148709229) (313339100403512605000) := rfl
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
  have hInt18 : (0 : Int) * 313339100403512605000 ≤ (908543517321148709229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908543517321148709229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G027082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62667820080702521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62667820080702520 rfl
  have hInt22 : (0 : Int) * 62667820080702521 ≤ (7416473577500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7416473577500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G027082F00LogValue.lo = N3.frac (2342815278203) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G027082F00LogValue.hi = N3.frac (2342815278205) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2342815278203 : Int) * (2199023255552 : Int) = (2342815278203 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F00LogValue.lo) = N3.frac (2342815278203) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2342815278205 : Int) * (2199023255552 : Int) = (2342815278205 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F00LogValue.hi) = N3.frac (2342815278205) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G027082F00AtanValue.lo = N3.frac (841128477609) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G027082F00AtanValue.hi = N3.frac (420564238805) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2342815278203 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (143792022651 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F00LogValue.lo) - (1 : Rat)) = N3.frac (143792022651) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (908543517321148709229 : Int) * (143792022651 : Int) * (689039968661067285503368232960000 : Int) = (130641310022061826038795780746079 : Int) * 313339100403512605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F00LogValue.lo) - (1 : Rat))) = N3.frac (130641310022061826038795780746079) (689039968661067285503368232960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1076624951032917633599012864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7416473577500000 : Int) * (841128477609 : Int) * (1076624951032917633599012864 : Int) = (194943972795935902381171875 : Int) * 62667820080702521 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G027082Y * q11EdgeS001G027082F00AtanValue.lo) = N3.frac (194943972795935902381171875) (1076624951032917633599012864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1076624951032917633599012864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((130641310022061826038795780746079 : Int) * 1076624951032917633599012864 + (194943972795935902381171875 : Int) * 689039968661067285503368232960000) * (689039968661067285503368232960000 : Int) = (255405452611460803562745780746079 : Int) * 689039968661067285503368232960000 * 1076624951032917633599012864 := rfl
  have hBridge57 : ((q11EdgeS001G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F00AtanValue.lo)) = N3.frac (255405452611460803562745780746079) (689039968661067285503368232960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2342815278205 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (143792022653 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F00LogValue.hi) - (1 : Rat)) = N3.frac (143792022653) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (908543517321148709229 : Int) * (143792022653 : Int) * (689039968661067285503368232960000 : Int) = (130641310023878913073438078164537 : Int) * 313339100403512605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F00LogValue.hi) - (1 : Rat))) = N3.frac (130641310023878913073438078164537) (689039968661067285503368232960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538312475516458816799506432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7416473577500000 : Int) * (420564238805 : Int) * (538312475516458816799506432 : Int) = (97471986398083833590234375 : Int) * 62667820080702521 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G027082Y * q11EdgeS001G027082F00AtanValue.hi) = N3.frac (97471986398083833590234375) (538312475516458816799506432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538312475516458816799506432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (689039968661067285503368232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((130641310023878913073438078164537 : Int) * 538312475516458816799506432 + (97471986398083833590234375 : Int) * 689039968661067285503368232960000) * (689039968661067285503368232960000 : Int) = (255405452613426220068938078164537 : Int) * 689039968661067285503368232960000 * 538312475516458816799506432 := rfl
  have hBridge77 : ((q11EdgeS001G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F00AtanValue.hi)) = N3.frac (255405452613426220068938078164537) (689039968661067285503368232960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (689039968661067285503368232960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (407554391205 : Int) * 689039968661067285503368232960000 ≤ (255405452611460803562745780746079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119741669628431379247905902690304 rfl
  have hInt80 : (255405452611460803562745780746079 : Int) * 1099511627776 < ((407554391205 : Int)+1) * 689039968661067285503368232960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 569298299032635906255462330269695 rfl
  have hBridge81 : (rdn ((q11EdgeS001G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F00AtanValue.lo))) = N3.frac (407554391205) 1099511627776 := root129_rdn_cert (407554391205 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (689039968661067285503368232960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((407554391209 : Int)-1) * 689039968661067285503368232960000 < (255405452613426220068938078164537 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213620065626541240979679411699711 rfl
  have hInt84 : (255405452613426220068938078164537 : Int) * 1099511627776 ≤ (407554391209 : Int) * 689039968661067285503368232960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 475419903034526044523688821260288 rfl
  have hBridge85 : (rup ((q11EdgeS001G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F00AtanValue.hi))) = N3.frac (407554391209) 1099511627776 := root129_rup_cert (407554391209 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G027082F00.g.lo = N3.frac (407554391205) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (407554391205 : Int) * 1099511627776 = (407554391205 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F00AtanValue.lo))) = q11EdgeS001G027082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G027082F00.g.hi = N3.frac (407554391209) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (407554391209 : Int) * 1099511627776 = (407554391209 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082F00AtanValue.hi))) = q11EdgeS001G027082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G027082F00.l.lo = N3.frac (2342815278203) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2342815278203 : Int) * 2199023255552 = (2342815278203 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F00LogValue.lo) = q11EdgeS001G027082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G027082F00.l.hi = N3.frac (2342815278205) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2342815278205 : Int) * 2199023255552 = (2342815278205 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082F00LogValue.hi) = q11EdgeS001G027082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G027082F00.a.lo = N3.frac (841128477609) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (841128477609 : Int) * 549755813888 = (841128477609 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G027082F00AtanValue.lo = q11EdgeS001G027082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G027082F00.a.hi = N3.frac (420564238805) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (420564238805 : Int) * 274877906944 = (420564238805 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G027082F00AtanValue.hi = q11EdgeS001G027082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G027082F00_exact : edge (q11EdgeS001G027082X + frequencyEdge 0) q11EdgeS001G027082Y = q11EdgeS001G027082F00 := by
  rw [q11EdgeS001G027082F00U_exact]
  exact q11EdgeS001G027082F00AtU_exact

end Li2Lean.P0.Q11Data
end
