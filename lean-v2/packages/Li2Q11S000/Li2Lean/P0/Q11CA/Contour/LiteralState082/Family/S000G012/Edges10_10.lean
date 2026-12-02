/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G012.Coordinates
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
def q11EdgeS000G012082F01U : Rat := ((4883155097913109158181 : Rat) / 1250114904365912845000)
def q11EdgeS000G012082F01LogArgument : Rat := ((23845956922756391127692252131868014479228761 : Rat) / 1562787274117795418332975970135994025000000)
def q11EdgeS000G012082F01AtanArgument : Rat := ((4883155097913109158181 : Rat) / 27444716825000000000)
theorem q11EdgeS000G012082F01U_exact : q11EdgeS000G012082X + frequencyEdge 1 = q11EdgeS000G012082F01U := by
  have hBridge1 : q11EdgeS000G012082X = N3.frac (3007982741364239890681) (1250114904365912845000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007982741364239890681 : Int) * 2 + (3 : Int) * 1250114904365912845000) * (1250114904365912845000 : Int) = (4883155097913109158181 : Int) * 1250114904365912845000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G012082X + frequencyEdge 1) = N3.frac (4883155097913109158181) (1250114904365912845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G012082F01U = N3.frac (4883155097913109158181) (1250114904365912845000) := rfl
  have hInt9 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4883155097913109158181 : Int) * 1250114904365912845000 = (4883155097913109158181 : Int) * 1250114904365912845000 := rfl
  have hBridge12 : (q11EdgeS000G012082X + frequencyEdge 1) = q11EdgeS000G012082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G012082F01LogArgument_exact : q11EdgeS000G012082F01U ^ 2 + q11EdgeS000G012082Y ^ 2 = q11EdgeS000G012082F01LogArgument := by
  have hBridge1 : q11EdgeS000G012082F01U = N3.frac (4883155097913109158181) (1250114904365912845000) := rfl
  have hInt2 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4883155097913109158181 : Int) * (4883155097913109158181 : Int) * (1562787274117795418332975970135994025000000 : Int) = (23845203710274786689611627131868014479228761 : Int) * 1250114904365912845000 * 1250114904365912845000 := rfl
  have hBridge6 : (q11EdgeS000G012082F01U * q11EdgeS000G012082F01U) = N3.frac (23845203710274786689611627131868014479228761) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F01U ^ 2) = (q11EdgeS000G012082F01U * q11EdgeS000G012082F01U) := pow_two q11EdgeS000G012082F01U
  have hBridge8 : (q11EdgeS000G012082F01U ^ 2) = N3.frac (23845203710274786689611627131868014479228761) (1562787274117795418332975970135994025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
  have hInt10 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62511490964711816733319038805439761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5488943365000000 : Int) * (5488943365000000 : Int) * (62511490964711816733319038805439761 : Int) = (30128499264177523225000000000000 : Int) * 250022980873182569 * 250022980873182569 := rfl
  have hBridge14 : (q11EdgeS000G012082Y * q11EdgeS000G012082Y) = N3.frac (30128499264177523225000000000000) (62511490964711816733319038805439761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G012082Y ^ 2) = (q11EdgeS000G012082Y * q11EdgeS000G012082Y) := pow_two q11EdgeS000G012082Y
  have hBridge16 : (q11EdgeS000G012082Y ^ 2) = N3.frac (30128499264177523225000000000000) (62511490964711816733319038805439761) := hBridge15.trans hBridge14
  have hInt17 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62511490964711816733319038805439761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23845203710274786689611627131868014479228761 : Int) * 62511490964711816733319038805439761 + (30128499264177523225000000000000 : Int) * 1562787274117795418332975970135994025000000) * (1562787274117795418332975970135994025000000 : Int) = (23845956922756391127692252131868014479228761 : Int) * 1562787274117795418332975970135994025000000 * 62511490964711816733319038805439761 := rfl
  have hBridge21 : ((q11EdgeS000G012082F01U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = N3.frac (23845956922756391127692252131868014479228761) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G012082F01LogArgument = N3.frac (23845956922756391127692252131868014479228761) (1562787274117795418332975970135994025000000) := rfl
  have hInt23 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23845956922756391127692252131868014479228761 : Int) * 1562787274117795418332975970135994025000000 = (23845956922756391127692252131868014479228761 : Int) * 1562787274117795418332975970135994025000000 := rfl
  have hBridge26 : ((q11EdgeS000G012082F01U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = q11EdgeS000G012082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G012082F01AtanArgument_exact : q11EdgeS000G012082F01U / q11EdgeS000G012082Y = q11EdgeS000G012082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G012082F01U = N3.frac (4883155097913109158181) (1250114904365912845000) := rfl
  have hBridge2 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5488943365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4883155097913109158181 : Int) * 250022980873182569 * (27444716825000000000 : Int) = (4883155097913109158181 : Int) * 1250114904365912845000 * (5488943365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G012082F01U / q11EdgeS000G012082Y) = N3.frac (4883155097913109158181) (27444716825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G012082F01AtanArgument = N3.frac (4883155097913109158181) (27444716825000000000) := rfl
  have hInt10 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4883155097913109158181 : Int) * 27444716825000000000 = (4883155097913109158181 : Int) * 27444716825000000000 := rfl
  have hBridge13 : (q11EdgeS000G012082F01U / q11EdgeS000G012082Y) = q11EdgeS000G012082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G012082F01LogK : Int := 4
def q11EdgeS000G012082F01LogDown : Rat := ((1048563492383 : Rat) / 1099511627776)
def q11EdgeS000G012082F01LogUp : Rat := ((32767609137 : Rat) / 34359738368)
def q11EdgeS000G012082F01LogY : Rat := ((-50948135393 : Rat) / 2148075120159)
theorem q11EdgeS000G012082F01LogK_exact : logRed q11EdgeS000G012082F01LogArgument = q11EdgeS000G012082F01LogK := by
  have hBridge1 : q11EdgeS000G012082F01LogArgument = N3.frac (23845956922756391127692252131868014479228761) (1562787274117795418332975970135994025000000) := rfl
  have hInt2 : (1562787274117795418332975970135994025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-462621571642820255991909076854023493307159 : Int) * 23845956922756391127692252131868014479228761 + (7058960775810002026967582832699145519067664 : Int) * 1562787274117795418332975970135994025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G012082F01LogArgument.num = (23845956922756391127692252131868014479228761 : Int) ∧ q11EdgeS000G012082F01LogArgument.den = (1562787274117795418332975970135994025000000 : Nat) := N3.canonical hInt2 (-462621571642820255991909076854023493307159) (7058960775810002026967582832699145519067664) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23845956922756391127692252131868014479228761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23845956922756391127692252131868014479228761 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23845956922756391127692252131868014479228761 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562787274117795418332975970135994025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562787274117795418332975970135994025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562787274117795418332975970135994025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25004596385884726693327615522175904400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23845956922756391127692252131868014479228761 : Int) * 1 * (25004596385884726693327615522175904400000000 : Int) = (23845956922756391127692252131868014479228761 : Int) * 1562787274117795418332975970135994025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G012082F01LogArgument / pow2z (4 : Int)) = N3.frac (23845956922756391127692252131868014479228761) (25004596385884726693327615522175904400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25004596385884726693327615522175904400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25004596385884726693327615522175904399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23845956922756391127692252131868014479228761 : Int) * 3 ≤ (4 : Int) * 25004596385884726693327615522175904400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28480514775269733390233705693099574162313717 rfl
  have hBridge42 : (q11EdgeS000G012082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25004596385884726693327615522175904400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25004596385884726693327615522175904399999999 rfl
  have hInt45 : (2 : Int) * 25004596385884726693327615522175904400000000 ≤ (23845956922756391127692252131868014479228761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21528677996499719996421525351252234637686283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G012082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G012082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G012082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23845956922756391127692252131868014479228761 : Int) - (Nat.log2 1562787274117795418332975970135994025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G012082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G012082F01LogDown_exact : rdn (q11EdgeS000G012082F01LogArgument / pow2z q11EdgeS000G012082F01LogK) = q11EdgeS000G012082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G012082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G012082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F01LogArgument = N3.frac (23845956922756391127692252131868014479228761) (1562787274117795418332975970135994025000000) := rfl
  have hInt10 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25004596385884726693327615522175904400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23845956922756391127692252131868014479228761 : Int) * 1 * (25004596385884726693327615522175904400000000 : Int) = (23845956922756391127692252131868014479228761 : Int) * 1562787274117795418332975970135994025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F01LogArgument / pow2z q11EdgeS000G012082F01LogK) = N3.frac (23845956922756391127692252131868014479228761) (25004596385884726693327615522175904400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25004596385884726693327615522175904400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048563492383 : Int) * 25004596385884726693327615522175904400000000 ≤ (23845956922756391127692252131868014479228761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5626558701164456382960302730415762985665536 rfl
  have hInt18 : (23845956922756391127692252131868014479228761 : Int) * 1099511627776 < ((1048563492383 : Int)+1) * 25004596385884726693327615522175904400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19378037684720270310367312791760141414334463 rfl
  have hBridge19 : (rdn (q11EdgeS000G012082F01LogArgument / pow2z q11EdgeS000G012082F01LogK)) = N3.frac (1048563492383) 1099511627776 := root129_rdn_cert (1048563492383 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082F01LogDown = N3.frac (1048563492383) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048563492383 : Int) * 1099511627776 = (1048563492383 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G012082F01LogArgument / pow2z q11EdgeS000G012082F01LogK)) = q11EdgeS000G012082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082F01LogUp_exact : rup (q11EdgeS000G012082F01LogArgument / pow2z q11EdgeS000G012082F01LogK) = q11EdgeS000G012082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G012082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G012082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F01LogArgument = N3.frac (23845956922756391127692252131868014479228761) (1562787274117795418332975970135994025000000) := rfl
  have hInt10 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25004596385884726693327615522175904400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23845956922756391127692252131868014479228761 : Int) * 1 * (25004596385884726693327615522175904400000000 : Int) = (23845956922756391127692252131868014479228761 : Int) * 1562787274117795418332975970135994025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F01LogArgument / pow2z q11EdgeS000G012082F01LogK) = N3.frac (23845956922756391127692252131868014479228761) (25004596385884726693327615522175904400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25004596385884726693327615522175904400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048563492384 : Int)-1) * 25004596385884726693327615522175904400000000 < (23845956922756391127692252131868014479228761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5626558701164456382960302730415762985665535 rfl
  have hInt18 : (23845956922756391127692252131868014479228761 : Int) * 1099511627776 ≤ (1048563492384 : Int) * 25004596385884726693327615522175904400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19378037684720270310367312791760141414334464 rfl
  have hBridge19 : (rup (q11EdgeS000G012082F01LogArgument / pow2z q11EdgeS000G012082F01LogK)) = N3.frac (1048563492384) 1099511627776 := root129_rup_cert (1048563492384 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082F01LogUp = N3.frac (32767609137) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048563492384 : Int) * 34359738368 = (32767609137 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G012082F01LogArgument / pow2z q11EdgeS000G012082F01LogK)) = q11EdgeS000G012082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082F01LogY_exact : logCoordinate q11EdgeS000G012082F01LogDown = q11EdgeS000G012082F01LogY := by
  have hBridge1 : q11EdgeS000G012082F01LogDown = N3.frac (1048563492383) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1048563492383 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-50948135393 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G012082F01LogDown - (1 : Rat)) = N3.frac (-50948135393) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1048563492383 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2148075120159 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G012082F01LogDown + (1 : Rat)) = N3.frac (2148075120159) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-50948135393 : Int) * 1099511627776 * (2148075120159 : Int) = (-50948135393 : Int) * 1099511627776 * (2148075120159 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G012082F01LogDown - (1 : Rat)) / (q11EdgeS000G012082F01LogDown + (1 : Rat))) = N3.frac (-50948135393) (2148075120159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G012082F01LogDown = ((q11EdgeS000G012082F01LogDown - (1 : Rat)) / (q11EdgeS000G012082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G012082F01LogDown = N3.frac (-50948135393) (2148075120159) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G012082F01LogY = N3.frac (-50948135393) (2148075120159) := rfl
  have hInt23 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-50948135393 : Int) * 2148075120159 = (-50948135393 : Int) * 2148075120159 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G012082F01LogDown = q11EdgeS000G012082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G012082F01LogH0 : Rat := ((805446754460164139801163690622550991292664279380807357745234374957467056215585241995779995778957420777372918570335145034703372 : Rat) / 805295698312965643155951381381741912282388501319325829585003675296058259783060712201768647900589750882136109801820199179704385)
def q11EdgeS000G012082F01LogH1 : Rat := ((58194483093613582183675310791011707293923905081115499952525172991807566341027948126780062281190196363 : Rat) / 174524518810548505001800750352639990212926590594763179188848101886372735105413702935090598017364115585)
def q11EdgeS000G012082F01LogH2 : Rat := ((7567667874325957832310521981651342723762908958433392323497162950077182811232 : Rat) / 37823134694327098321745101701713906833006376305786729872740188592197449070785)
def q11EdgeS000G012082F01LogH3 : Rat := ((234304489461809418924651994728876559317374087441335 : Rat) / 1639413794526094310986063452439986913106174248769997)
def q11EdgeS000G012082F01LogH4 : Rat := ((5642206150311926255935348 : Rat) / 50756493940307125170038091)
def q11EdgeS000G012082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082F01LogP1 : Rat := ((2595712500023459264449 : Rat) / 4614226721846102288185281)
def q11EdgeS000G012082F01LogP2 : Rat := ((6737723382778037011942700162088488115273601 : Rat) / 21291088240598627415403421460259570300080185048961)
def q11EdgeS000G012082F01LogP3 : Rat := ((17489192806377297431983116917017388281254676042547297001847510849 : Rat) / 98241908296953502134402861562893264501315263131913584085039450888824543041)
def q11EdgeS000G012082F01LogP4 : Rat := ((45396916382833914259460829844590318009265874787111817703708048820591398098579087507201 : Rat) / 453310438468957155848833117799064909643965170376008257633371693211357753520555072558676877967179521)
def q11EdgeS000G012082F01LogP5 : Rat := ((117837343317441754933804760606634629443107782850585359500218456382663716482130025845604678297472540450797249 : Rat) / 2091677138475235436768704886705823148785424678751495661259749805963787687748209642082515968572960391901652233251481036830401)
def q11EdgeS000G012082F01LogP6 : Rat := ((305871865018639408702465158749295866947149090228577037050012748966148351410672414776750581774343436647382033609663602337172700801 : Rat) / 9651472545827021362113001551083797467824585407252446059473719808770377447925977761955757561741903954888044262412839812873939251425003212042461527681)
theorem q11EdgeS000G012082F01LogH6_exact : hsum (q11EdgeS000G012082F01LogY ^ 2) 6 0 = q11EdgeS000G012082F01LogH6 := by
  have hBridge1 : q11EdgeS000G012082F01LogY = N3.frac (-50948135393) (2148075120159) := rfl
  have hInt2 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50948135393 : Int) * (-50948135393 : Int) * (4614226721846102288185281 : Int) = (2595712500023459264449 : Int) * 2148075120159 * 2148075120159 := rfl
  have hBridge6 : (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) = N3.frac (2595712500023459264449) (4614226721846102288185281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F01LogY ^ 2) = (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) := pow_two q11EdgeS000G012082F01LogY
  have hBridge8 : (q11EdgeS000G012082F01LogY ^ 2) = N3.frac (2595712500023459264449) (4614226721846102288185281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G012082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G012082F01LogH5_exact : hsum (q11EdgeS000G012082F01LogY ^ 2) 5 1 = q11EdgeS000G012082F01LogH5 := by
  have hBridge1 : q11EdgeS000G012082F01LogY = N3.frac (-50948135393) (2148075120159) := rfl
  have hInt2 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50948135393 : Int) * (-50948135393 : Int) * (4614226721846102288185281 : Int) = (2595712500023459264449 : Int) * 2148075120159 * 2148075120159 := rfl
  have hBridge6 : (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) = N3.frac (2595712500023459264449) (4614226721846102288185281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F01LogY ^ 2) = (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) := pow_two q11EdgeS000G012082F01LogY
  have hBridge8 : (q11EdgeS000G012082F01LogY ^ 2) = N3.frac (2595712500023459264449) (4614226721846102288185281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2595712500023459264449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4614226721846102288185281 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G012082F01LogY ^ 2) * q11EdgeS000G012082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082F01LogY ^ 2) * q11EdgeS000G012082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082F01LogY ^ 2) * q11EdgeS000G012082F01LogH6)) = q11EdgeS000G012082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F01LogY ^ 2) 5 0 q11EdgeS000G012082F01LogH6 q11EdgeS000G012082F01LogH5 q11EdgeS000G012082F01LogH6_exact hBridge32
theorem q11EdgeS000G012082F01LogH4_exact : hsum (q11EdgeS000G012082F01LogY ^ 2) 4 2 = q11EdgeS000G012082F01LogH4 := by
  have hBridge1 : q11EdgeS000G012082F01LogY = N3.frac (-50948135393) (2148075120159) := rfl
  have hInt2 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50948135393 : Int) * (-50948135393 : Int) * (4614226721846102288185281 : Int) = (2595712500023459264449 : Int) * 2148075120159 * 2148075120159 := rfl
  have hBridge6 : (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) = N3.frac (2595712500023459264449) (4614226721846102288185281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F01LogY ^ 2) = (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) := pow_two q11EdgeS000G012082F01LogY
  have hBridge8 : (q11EdgeS000G012082F01LogY ^ 2) = N3.frac (2595712500023459264449) (4614226721846102288185281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F01LogH4 = N3.frac (5642206150311926255935348) (50756493940307125170038091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50756493940307125170038091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2595712500023459264449 : Int) * (1 : Int) * (50756493940307125170038091 : Int) = (2595712500023459264449 : Int) * 4614226721846102288185281 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G012082F01LogY ^ 2) * q11EdgeS000G012082F01LogH5) = N3.frac (2595712500023459264449) (50756493940307125170038091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50756493940307125170038091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50756493940307125170038091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50756493940307125170038091 + (2595712500023459264449 : Int) * 9) * (50756493940307125170038091 : Int) = (5642206150311926255935348 : Int) * 9 * 50756493940307125170038091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082F01LogY ^ 2) * q11EdgeS000G012082F01LogH5)) = N3.frac (5642206150311926255935348) (50756493940307125170038091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50756493940307125170038091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50756493940307125170038091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5642206150311926255935348 : Int) * 50756493940307125170038091 = (5642206150311926255935348 : Int) * 50756493940307125170038091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082F01LogY ^ 2) * q11EdgeS000G012082F01LogH5)) = q11EdgeS000G012082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F01LogY ^ 2) 4 1 q11EdgeS000G012082F01LogH5 q11EdgeS000G012082F01LogH4 q11EdgeS000G012082F01LogH5_exact hBridge32
theorem q11EdgeS000G012082F01LogH3_exact : hsum (q11EdgeS000G012082F01LogY ^ 2) 3 3 = q11EdgeS000G012082F01LogH3 := by
  have hBridge1 : q11EdgeS000G012082F01LogY = N3.frac (-50948135393) (2148075120159) := rfl
  have hInt2 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50948135393 : Int) * (-50948135393 : Int) * (4614226721846102288185281 : Int) = (2595712500023459264449 : Int) * 2148075120159 * 2148075120159 := rfl
  have hBridge6 : (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) = N3.frac (2595712500023459264449) (4614226721846102288185281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F01LogY ^ 2) = (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) := pow_two q11EdgeS000G012082F01LogY
  have hBridge8 : (q11EdgeS000G012082F01LogY ^ 2) = N3.frac (2595712500023459264449) (4614226721846102288185281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F01LogH3 = N3.frac (234304489461809418924651994728876559317374087441335) (1639413794526094310986063452439986913106174248769997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F01LogH4 = N3.frac (5642206150311926255935348) (50756493940307125170038091) := rfl
  have hInt19 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50756493940307125170038091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (234201970646584901569437636062855273300882035538571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2595712500023459264449 : Int) * (5642206150311926255935348 : Int) * (234201970646584901569437636062855273300882035538571 : Int) = (14645545032073907887765523717326573784578843252 : Int) * 4614226721846102288185281 * 50756493940307125170038091 := rfl
  have hBridge23 : ((q11EdgeS000G012082F01LogY ^ 2) * q11EdgeS000G012082F01LogH4) = N3.frac (14645545032073907887765523717326573784578843252) (234201970646584901569437636062855273300882035538571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (234201970646584901569437636062855273300882035538571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1639413794526094310986063452439986913106174248769997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 234201970646584901569437636062855273300882035538571 + (14645545032073907887765523717326573784578843252 : Int) * 7) * (1639413794526094310986063452439986913106174248769997 : Int) = (234304489461809418924651994728876559317374087441335 : Int) * 7 * 234201970646584901569437636062855273300882035538571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082F01LogY ^ 2) * q11EdgeS000G012082F01LogH4)) = N3.frac (234304489461809418924651994728876559317374087441335) (1639413794526094310986063452439986913106174248769997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1639413794526094310986063452439986913106174248769997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1639413794526094310986063452439986913106174248769997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234304489461809418924651994728876559317374087441335 : Int) * 1639413794526094310986063452439986913106174248769997 = (234304489461809418924651994728876559317374087441335 : Int) * 1639413794526094310986063452439986913106174248769997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082F01LogY ^ 2) * q11EdgeS000G012082F01LogH4)) = q11EdgeS000G012082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F01LogY ^ 2) 3 2 q11EdgeS000G012082F01LogH4 q11EdgeS000G012082F01LogH3 q11EdgeS000G012082F01LogH4_exact hBridge32
theorem q11EdgeS000G012082F01LogH2_exact : hsum (q11EdgeS000G012082F01LogY ^ 2) 2 4 = q11EdgeS000G012082F01LogH2 := by
  have hBridge1 : q11EdgeS000G012082F01LogY = N3.frac (-50948135393) (2148075120159) := rfl
  have hInt2 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50948135393 : Int) * (-50948135393 : Int) * (4614226721846102288185281 : Int) = (2595712500023459264449 : Int) * 2148075120159 * 2148075120159 := rfl
  have hBridge6 : (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) = N3.frac (2595712500023459264449) (4614226721846102288185281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F01LogY ^ 2) = (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) := pow_two q11EdgeS000G012082F01LogY
  have hBridge8 : (q11EdgeS000G012082F01LogY ^ 2) = N3.frac (2595712500023459264449) (4614226721846102288185281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F01LogH2 = N3.frac (7567667874325957832310521981651342723762908958433392323497162950077182811232) (37823134694327098321745101701713906833006376305786729872740188592197449070785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F01LogH3 = N3.frac (234304489461809418924651994728876559317374087441335) (1639413794526094310986063452439986913106174248769997) := rfl
  have hInt19 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1639413794526094310986063452439986913106174248769997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7564626938865419664349020340342781366601275261157345974548037718439489814157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2595712500023459264449 : Int) * (234304489461809418924651994728876559317374087441335 : Int) * (7564626938865419664349020340342781366601275261157345974548037718439489814157 : Int) = (608187092107633592300328261712271432326739455209269789825046327538599415 : Int) * 4614226721846102288185281 * 1639413794526094310986063452439986913106174248769997 := rfl
  have hBridge23 : ((q11EdgeS000G012082F01LogY ^ 2) * q11EdgeS000G012082F01LogH3) = N3.frac (608187092107633592300328261712271432326739455209269789825046327538599415) (7564626938865419664349020340342781366601275261157345974548037718439489814157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7564626938865419664349020340342781366601275261157345974548037718439489814157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37823134694327098321745101701713906833006376305786729872740188592197449070785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7564626938865419664349020340342781366601275261157345974548037718439489814157 + (608187092107633592300328261712271432326739455209269789825046327538599415 : Int) * 5) * (37823134694327098321745101701713906833006376305786729872740188592197449070785 : Int) = (7567667874325957832310521981651342723762908958433392323497162950077182811232 : Int) * 5 * 7564626938865419664349020340342781366601275261157345974548037718439489814157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082F01LogY ^ 2) * q11EdgeS000G012082F01LogH3)) = N3.frac (7567667874325957832310521981651342723762908958433392323497162950077182811232) (37823134694327098321745101701713906833006376305786729872740188592197449070785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37823134694327098321745101701713906833006376305786729872740188592197449070785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37823134694327098321745101701713906833006376305786729872740188592197449070785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7567667874325957832310521981651342723762908958433392323497162950077182811232 : Int) * 37823134694327098321745101701713906833006376305786729872740188592197449070785 = (7567667874325957832310521981651342723762908958433392323497162950077182811232 : Int) * 37823134694327098321745101701713906833006376305786729872740188592197449070785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082F01LogY ^ 2) * q11EdgeS000G012082F01LogH3)) = q11EdgeS000G012082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F01LogY ^ 2) 2 3 q11EdgeS000G012082F01LogH3 q11EdgeS000G012082F01LogH2 q11EdgeS000G012082F01LogH3_exact hBridge32
theorem q11EdgeS000G012082F01LogH1_exact : hsum (q11EdgeS000G012082F01LogY ^ 2) 1 5 = q11EdgeS000G012082F01LogH1 := by
  have hBridge1 : q11EdgeS000G012082F01LogY = N3.frac (-50948135393) (2148075120159) := rfl
  have hInt2 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50948135393 : Int) * (-50948135393 : Int) * (4614226721846102288185281 : Int) = (2595712500023459264449 : Int) * 2148075120159 * 2148075120159 := rfl
  have hBridge6 : (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) = N3.frac (2595712500023459264449) (4614226721846102288185281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F01LogY ^ 2) = (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) := pow_two q11EdgeS000G012082F01LogY
  have hBridge8 : (q11EdgeS000G012082F01LogY ^ 2) = N3.frac (2595712500023459264449) (4614226721846102288185281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F01LogH1 = N3.frac (58194483093613582183675310791011707293923905081115499952525172991807566341027948126780062281190196363) (174524518810548505001800750352639990212926590594763179188848101886372735105413702935090598017364115585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F01LogH2 = N3.frac (7567667874325957832310521981651342723762908958433392323497162950077182811232) (37823134694327098321745101701713906833006376305786729872740188592197449070785) := rfl
  have hInt19 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37823134694327098321745101701713906833006376305786729872740188592197449070785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (174524518810548505001800750352639990212926590594763179188848101886372735105413702935090598017364115585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2595712500023459264449 : Int) * (7567667874325957832310521981651342723762908958433392323497162950077182811232 : Int) * (174524518810548505001800750352639990212926590594763179188848101886372735105413702935090598017364115585 : Int) = (19643490097413849741727340131710556281708216194440222909139029683321305890047148416529608735491168 : Int) * 4614226721846102288185281 * 37823134694327098321745101701713906833006376305786729872740188592197449070785 := rfl
  have hBridge23 : ((q11EdgeS000G012082F01LogY ^ 2) * q11EdgeS000G012082F01LogH2) = N3.frac (19643490097413849741727340131710556281708216194440222909139029683321305890047148416529608735491168) (174524518810548505001800750352639990212926590594763179188848101886372735105413702935090598017364115585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (174524518810548505001800750352639990212926590594763179188848101886372735105413702935090598017364115585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (174524518810548505001800750352639990212926590594763179188848101886372735105413702935090598017364115585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 174524518810548505001800750352639990212926590594763179188848101886372735105413702935090598017364115585 + (19643490097413849741727340131710556281708216194440222909139029683321305890047148416529608735491168 : Int) * 3) * (174524518810548505001800750352639990212926590594763179188848101886372735105413702935090598017364115585 : Int) = (58194483093613582183675310791011707293923905081115499952525172991807566341027948126780062281190196363 : Int) * 3 * 174524518810548505001800750352639990212926590594763179188848101886372735105413702935090598017364115585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082F01LogY ^ 2) * q11EdgeS000G012082F01LogH2)) = N3.frac (58194483093613582183675310791011707293923905081115499952525172991807566341027948126780062281190196363) (174524518810548505001800750352639990212926590594763179188848101886372735105413702935090598017364115585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (174524518810548505001800750352639990212926590594763179188848101886372735105413702935090598017364115585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (174524518810548505001800750352639990212926590594763179188848101886372735105413702935090598017364115585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58194483093613582183675310791011707293923905081115499952525172991807566341027948126780062281190196363 : Int) * 174524518810548505001800750352639990212926590594763179188848101886372735105413702935090598017364115585 = (58194483093613582183675310791011707293923905081115499952525172991807566341027948126780062281190196363 : Int) * 174524518810548505001800750352639990212926590594763179188848101886372735105413702935090598017364115585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082F01LogY ^ 2) * q11EdgeS000G012082F01LogH2)) = q11EdgeS000G012082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F01LogY ^ 2) 1 4 q11EdgeS000G012082F01LogH2 q11EdgeS000G012082F01LogH1 q11EdgeS000G012082F01LogH2_exact hBridge32
theorem q11EdgeS000G012082F01LogH0_exact : hsum (q11EdgeS000G012082F01LogY ^ 2) 0 6 = q11EdgeS000G012082F01LogH0 := by
  have hBridge1 : q11EdgeS000G012082F01LogY = N3.frac (-50948135393) (2148075120159) := rfl
  have hInt2 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50948135393 : Int) * (-50948135393 : Int) * (4614226721846102288185281 : Int) = (2595712500023459264449 : Int) * 2148075120159 * 2148075120159 := rfl
  have hBridge6 : (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) = N3.frac (2595712500023459264449) (4614226721846102288185281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F01LogY ^ 2) = (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) := pow_two q11EdgeS000G012082F01LogY
  have hBridge8 : (q11EdgeS000G012082F01LogY ^ 2) = N3.frac (2595712500023459264449) (4614226721846102288185281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082F01LogH0 = N3.frac (805446754460164139801163690622550991292664279380807357745234374957467056215585241995779995778957420777372918570335145034703372) (805295698312965643155951381381741912282388501319325829585003675296058259783060712201768647900589750882136109801820199179704385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082F01LogH1 = N3.frac (58194483093613582183675310791011707293923905081115499952525172991807566341027948126780062281190196363) (174524518810548505001800750352639990212926590594763179188848101886372735105413702935090598017364115585) := rfl
  have hInt19 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (174524518810548505001800750352639990212926590594763179188848101886372735105413702935090598017364115585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (805295698312965643155951381381741912282388501319325829585003675296058259783060712201768647900589750882136109801820199179704385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2595712500023459264449 : Int) * (58194483093613582183675310791011707293923905081115499952525172991807566341027948126780062281190196363 : Int) * (805295698312965643155951381381741912282388501319325829585003675296058259783060712201768647900589750882136109801820199179704385 : Int) = (151056147198496645212309240809079010275778061481528160230699661408796432524529794011347878367669895236808768514945854998987 : Int) * 4614226721846102288185281 * 174524518810548505001800750352639990212926590594763179188848101886372735105413702935090598017364115585 := rfl
  have hBridge23 : ((q11EdgeS000G012082F01LogY ^ 2) * q11EdgeS000G012082F01LogH1) = N3.frac (151056147198496645212309240809079010275778061481528160230699661408796432524529794011347878367669895236808768514945854998987) (805295698312965643155951381381741912282388501319325829585003675296058259783060712201768647900589750882136109801820199179704385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (805295698312965643155951381381741912282388501319325829585003675296058259783060712201768647900589750882136109801820199179704385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (805295698312965643155951381381741912282388501319325829585003675296058259783060712201768647900589750882136109801820199179704385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 805295698312965643155951381381741912282388501319325829585003675296058259783060712201768647900589750882136109801820199179704385 + (151056147198496645212309240809079010275778061481528160230699661408796432524529794011347878367669895236808768514945854998987 : Int) * 1) * (805295698312965643155951381381741912282388501319325829585003675296058259783060712201768647900589750882136109801820199179704385 : Int) = (805446754460164139801163690622550991292664279380807357745234374957467056215585241995779995778957420777372918570335145034703372 : Int) * 1 * 805295698312965643155951381381741912282388501319325829585003675296058259783060712201768647900589750882136109801820199179704385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082F01LogY ^ 2) * q11EdgeS000G012082F01LogH1)) = N3.frac (805446754460164139801163690622550991292664279380807357745234374957467056215585241995779995778957420777372918570335145034703372) (805295698312965643155951381381741912282388501319325829585003675296058259783060712201768647900589750882136109801820199179704385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (805295698312965643155951381381741912282388501319325829585003675296058259783060712201768647900589750882136109801820199179704385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (805295698312965643155951381381741912282388501319325829585003675296058259783060712201768647900589750882136109801820199179704385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (805446754460164139801163690622550991292664279380807357745234374957467056215585241995779995778957420777372918570335145034703372 : Int) * 805295698312965643155951381381741912282388501319325829585003675296058259783060712201768647900589750882136109801820199179704385 = (805446754460164139801163690622550991292664279380807357745234374957467056215585241995779995778957420777372918570335145034703372 : Int) * 805295698312965643155951381381741912282388501319325829585003675296058259783060712201768647900589750882136109801820199179704385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082F01LogY ^ 2) * q11EdgeS000G012082F01LogH1)) = q11EdgeS000G012082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082F01LogY ^ 2) 0 5 q11EdgeS000G012082F01LogH1 q11EdgeS000G012082F01LogH0 q11EdgeS000G012082F01LogH1_exact hBridge32
theorem q11EdgeS000G012082F01LogP0_exact : (q11EdgeS000G012082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G012082F01LogP0 := by
  have hBridge1 : q11EdgeS000G012082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G012082F01LogP1_exact : (q11EdgeS000G012082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G012082F01LogP1 := by
  have hBridge1 : q11EdgeS000G012082F01LogP1 = N3.frac (2595712500023459264449) (4614226721846102288185281) := rfl
  have hBridge2 : q11EdgeS000G012082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082F01LogY = N3.frac (-50948135393) (2148075120159) := rfl
  have hInt4 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50948135393 : Int) * (-50948135393 : Int) * (4614226721846102288185281 : Int) = (2595712500023459264449 : Int) * 2148075120159 * 2148075120159 := rfl
  have hBridge8 : (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) = N3.frac (2595712500023459264449) (4614226721846102288185281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F01LogY ^ 2) = (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) := pow_two q11EdgeS000G012082F01LogY
  have hBridge10 : (q11EdgeS000G012082F01LogY ^ 2) = N3.frac (2595712500023459264449) (4614226721846102288185281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2595712500023459264449 : Int) * (4614226721846102288185281 : Int) = (2595712500023459264449 : Int) * 1 * 4614226721846102288185281 := rfl
  have hBridge15 : (q11EdgeS000G012082F01LogP0 * (q11EdgeS000G012082F01LogY ^ 2)) = N3.frac (2595712500023459264449) (4614226721846102288185281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2595712500023459264449 : Int) * 4614226721846102288185281 = (2595712500023459264449 : Int) * 4614226721846102288185281 := rfl
  have hBridge19 : (q11EdgeS000G012082F01LogP0 * (q11EdgeS000G012082F01LogY ^ 2)) = q11EdgeS000G012082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F01LogY ^ 2) 0 q11EdgeS000G012082F01LogP0 q11EdgeS000G012082F01LogP1 q11EdgeS000G012082F01LogP0_exact hBridge19
theorem q11EdgeS000G012082F01LogP2_exact : (q11EdgeS000G012082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G012082F01LogP2 := by
  have hBridge1 : q11EdgeS000G012082F01LogP2 = N3.frac (6737723382778037011942700162088488115273601) (21291088240598627415403421460259570300080185048961) := rfl
  have hBridge2 : q11EdgeS000G012082F01LogP1 = N3.frac (2595712500023459264449) (4614226721846102288185281) := rfl
  have hBridge3 : q11EdgeS000G012082F01LogY = N3.frac (-50948135393) (2148075120159) := rfl
  have hInt4 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50948135393 : Int) * (-50948135393 : Int) * (4614226721846102288185281 : Int) = (2595712500023459264449 : Int) * 2148075120159 * 2148075120159 := rfl
  have hBridge8 : (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) = N3.frac (2595712500023459264449) (4614226721846102288185281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F01LogY ^ 2) = (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) := pow_two q11EdgeS000G012082F01LogY
  have hBridge10 : (q11EdgeS000G012082F01LogY ^ 2) = N3.frac (2595712500023459264449) (4614226721846102288185281) := hBridge9.trans hBridge8
  have hInt11 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21291088240598627415403421460259570300080185048961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2595712500023459264449 : Int) * (2595712500023459264449 : Int) * (21291088240598627415403421460259570300080185048961 : Int) = (6737723382778037011942700162088488115273601 : Int) * 4614226721846102288185281 * 4614226721846102288185281 := rfl
  have hBridge15 : (q11EdgeS000G012082F01LogP1 * (q11EdgeS000G012082F01LogY ^ 2)) = N3.frac (6737723382778037011942700162088488115273601) (21291088240598627415403421460259570300080185048961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21291088240598627415403421460259570300080185048961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21291088240598627415403421460259570300080185048961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6737723382778037011942700162088488115273601 : Int) * 21291088240598627415403421460259570300080185048961 = (6737723382778037011942700162088488115273601 : Int) * 21291088240598627415403421460259570300080185048961 := rfl
  have hBridge19 : (q11EdgeS000G012082F01LogP1 * (q11EdgeS000G012082F01LogY ^ 2)) = q11EdgeS000G012082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F01LogY ^ 2) 1 q11EdgeS000G012082F01LogP1 q11EdgeS000G012082F01LogP2 q11EdgeS000G012082F01LogP1_exact hBridge19
theorem q11EdgeS000G012082F01LogP3_exact : (q11EdgeS000G012082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G012082F01LogP3 := by
  have hBridge1 : q11EdgeS000G012082F01LogP3 = N3.frac (17489192806377297431983116917017388281254676042547297001847510849) (98241908296953502134402861562893264501315263131913584085039450888824543041) := rfl
  have hBridge2 : q11EdgeS000G012082F01LogP2 = N3.frac (6737723382778037011942700162088488115273601) (21291088240598627415403421460259570300080185048961) := rfl
  have hBridge3 : q11EdgeS000G012082F01LogY = N3.frac (-50948135393) (2148075120159) := rfl
  have hInt4 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50948135393 : Int) * (-50948135393 : Int) * (4614226721846102288185281 : Int) = (2595712500023459264449 : Int) * 2148075120159 * 2148075120159 := rfl
  have hBridge8 : (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) = N3.frac (2595712500023459264449) (4614226721846102288185281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F01LogY ^ 2) = (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) := pow_two q11EdgeS000G012082F01LogY
  have hBridge10 : (q11EdgeS000G012082F01LogY ^ 2) = N3.frac (2595712500023459264449) (4614226721846102288185281) := hBridge9.trans hBridge8
  have hInt11 : (21291088240598627415403421460259570300080185048961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98241908296953502134402861562893264501315263131913584085039450888824543041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6737723382778037011942700162088488115273601 : Int) * (2595712500023459264449 : Int) * (98241908296953502134402861562893264501315263131913584085039450888824543041 : Int) = (17489192806377297431983116917017388281254676042547297001847510849 : Int) * 21291088240598627415403421460259570300080185048961 * 4614226721846102288185281 := rfl
  have hBridge15 : (q11EdgeS000G012082F01LogP2 * (q11EdgeS000G012082F01LogY ^ 2)) = N3.frac (17489192806377297431983116917017388281254676042547297001847510849) (98241908296953502134402861562893264501315263131913584085039450888824543041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98241908296953502134402861562893264501315263131913584085039450888824543041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98241908296953502134402861562893264501315263131913584085039450888824543041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17489192806377297431983116917017388281254676042547297001847510849 : Int) * 98241908296953502134402861562893264501315263131913584085039450888824543041 = (17489192806377297431983116917017388281254676042547297001847510849 : Int) * 98241908296953502134402861562893264501315263131913584085039450888824543041 := rfl
  have hBridge19 : (q11EdgeS000G012082F01LogP2 * (q11EdgeS000G012082F01LogY ^ 2)) = q11EdgeS000G012082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F01LogY ^ 2) 2 q11EdgeS000G012082F01LogP2 q11EdgeS000G012082F01LogP3 q11EdgeS000G012082F01LogP2_exact hBridge19
theorem q11EdgeS000G012082F01LogP4_exact : (q11EdgeS000G012082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G012082F01LogP4 := by
  have hBridge1 : q11EdgeS000G012082F01LogP4 = N3.frac (45396916382833914259460829844590318009265874787111817703708048820591398098579087507201) (453310438468957155848833117799064909643965170376008257633371693211357753520555072558676877967179521) := rfl
  have hBridge2 : q11EdgeS000G012082F01LogP3 = N3.frac (17489192806377297431983116917017388281254676042547297001847510849) (98241908296953502134402861562893264501315263131913584085039450888824543041) := rfl
  have hBridge3 : q11EdgeS000G012082F01LogY = N3.frac (-50948135393) (2148075120159) := rfl
  have hInt4 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50948135393 : Int) * (-50948135393 : Int) * (4614226721846102288185281 : Int) = (2595712500023459264449 : Int) * 2148075120159 * 2148075120159 := rfl
  have hBridge8 : (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) = N3.frac (2595712500023459264449) (4614226721846102288185281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F01LogY ^ 2) = (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) := pow_two q11EdgeS000G012082F01LogY
  have hBridge10 : (q11EdgeS000G012082F01LogY ^ 2) = N3.frac (2595712500023459264449) (4614226721846102288185281) := hBridge9.trans hBridge8
  have hInt11 : (98241908296953502134402861562893264501315263131913584085039450888824543041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (453310438468957155848833117799064909643965170376008257633371693211357753520555072558676877967179521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17489192806377297431983116917017388281254676042547297001847510849 : Int) * (2595712500023459264449 : Int) * (453310438468957155848833117799064909643965170376008257633371693211357753520555072558676877967179521 : Int) = (45396916382833914259460829844590318009265874787111817703708048820591398098579087507201 : Int) * 98241908296953502134402861562893264501315263131913584085039450888824543041 * 4614226721846102288185281 := rfl
  have hBridge15 : (q11EdgeS000G012082F01LogP3 * (q11EdgeS000G012082F01LogY ^ 2)) = N3.frac (45396916382833914259460829844590318009265874787111817703708048820591398098579087507201) (453310438468957155848833117799064909643965170376008257633371693211357753520555072558676877967179521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (453310438468957155848833117799064909643965170376008257633371693211357753520555072558676877967179521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (453310438468957155848833117799064909643965170376008257633371693211357753520555072558676877967179521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45396916382833914259460829844590318009265874787111817703708048820591398098579087507201 : Int) * 453310438468957155848833117799064909643965170376008257633371693211357753520555072558676877967179521 = (45396916382833914259460829844590318009265874787111817703708048820591398098579087507201 : Int) * 453310438468957155848833117799064909643965170376008257633371693211357753520555072558676877967179521 := rfl
  have hBridge19 : (q11EdgeS000G012082F01LogP3 * (q11EdgeS000G012082F01LogY ^ 2)) = q11EdgeS000G012082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F01LogY ^ 2) 3 q11EdgeS000G012082F01LogP3 q11EdgeS000G012082F01LogP4 q11EdgeS000G012082F01LogP3_exact hBridge19
theorem q11EdgeS000G012082F01LogP5_exact : (q11EdgeS000G012082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G012082F01LogP5 := by
  have hBridge1 : q11EdgeS000G012082F01LogP5 = N3.frac (117837343317441754933804760606634629443107782850585359500218456382663716482130025845604678297472540450797249) (2091677138475235436768704886705823148785424678751495661259749805963787687748209642082515968572960391901652233251481036830401) := rfl
  have hBridge2 : q11EdgeS000G012082F01LogP4 = N3.frac (45396916382833914259460829844590318009265874787111817703708048820591398098579087507201) (453310438468957155848833117799064909643965170376008257633371693211357753520555072558676877967179521) := rfl
  have hBridge3 : q11EdgeS000G012082F01LogY = N3.frac (-50948135393) (2148075120159) := rfl
  have hInt4 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50948135393 : Int) * (-50948135393 : Int) * (4614226721846102288185281 : Int) = (2595712500023459264449 : Int) * 2148075120159 * 2148075120159 := rfl
  have hBridge8 : (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) = N3.frac (2595712500023459264449) (4614226721846102288185281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F01LogY ^ 2) = (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) := pow_two q11EdgeS000G012082F01LogY
  have hBridge10 : (q11EdgeS000G012082F01LogY ^ 2) = N3.frac (2595712500023459264449) (4614226721846102288185281) := hBridge9.trans hBridge8
  have hInt11 : (453310438468957155848833117799064909643965170376008257633371693211357753520555072558676877967179521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2091677138475235436768704886705823148785424678751495661259749805963787687748209642082515968572960391901652233251481036830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45396916382833914259460829844590318009265874787111817703708048820591398098579087507201 : Int) * (2595712500023459264449 : Int) * (2091677138475235436768704886705823148785424678751495661259749805963787687748209642082515968572960391901652233251481036830401 : Int) = (117837343317441754933804760606634629443107782850585359500218456382663716482130025845604678297472540450797249 : Int) * 453310438468957155848833117799064909643965170376008257633371693211357753520555072558676877967179521 * 4614226721846102288185281 := rfl
  have hBridge15 : (q11EdgeS000G012082F01LogP4 * (q11EdgeS000G012082F01LogY ^ 2)) = N3.frac (117837343317441754933804760606634629443107782850585359500218456382663716482130025845604678297472540450797249) (2091677138475235436768704886705823148785424678751495661259749805963787687748209642082515968572960391901652233251481036830401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2091677138475235436768704886705823148785424678751495661259749805963787687748209642082515968572960391901652233251481036830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2091677138475235436768704886705823148785424678751495661259749805963787687748209642082515968572960391901652233251481036830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (117837343317441754933804760606634629443107782850585359500218456382663716482130025845604678297472540450797249 : Int) * 2091677138475235436768704886705823148785424678751495661259749805963787687748209642082515968572960391901652233251481036830401 = (117837343317441754933804760606634629443107782850585359500218456382663716482130025845604678297472540450797249 : Int) * 2091677138475235436768704886705823148785424678751495661259749805963787687748209642082515968572960391901652233251481036830401 := rfl
  have hBridge19 : (q11EdgeS000G012082F01LogP4 * (q11EdgeS000G012082F01LogY ^ 2)) = q11EdgeS000G012082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F01LogY ^ 2) 4 q11EdgeS000G012082F01LogP4 q11EdgeS000G012082F01LogP5 q11EdgeS000G012082F01LogP4_exact hBridge19
theorem q11EdgeS000G012082F01LogP6_exact : (q11EdgeS000G012082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G012082F01LogP6 := by
  have hBridge1 : q11EdgeS000G012082F01LogP6 = N3.frac (305871865018639408702465158749295866947149090228577037050012748966148351410672414776750581774343436647382033609663602337172700801) (9651472545827021362113001551083797467824585407252446059473719808770377447925977761955757561741903954888044262412839812873939251425003212042461527681) := rfl
  have hBridge2 : q11EdgeS000G012082F01LogP5 = N3.frac (117837343317441754933804760606634629443107782850585359500218456382663716482130025845604678297472540450797249) (2091677138475235436768704886705823148785424678751495661259749805963787687748209642082515968572960391901652233251481036830401) := rfl
  have hBridge3 : q11EdgeS000G012082F01LogY = N3.frac (-50948135393) (2148075120159) := rfl
  have hInt4 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50948135393 : Int) * (-50948135393 : Int) * (4614226721846102288185281 : Int) = (2595712500023459264449 : Int) * 2148075120159 * 2148075120159 := rfl
  have hBridge8 : (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) = N3.frac (2595712500023459264449) (4614226721846102288185281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F01LogY ^ 2) = (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) := pow_two q11EdgeS000G012082F01LogY
  have hBridge10 : (q11EdgeS000G012082F01LogY ^ 2) = N3.frac (2595712500023459264449) (4614226721846102288185281) := hBridge9.trans hBridge8
  have hInt11 : (2091677138475235436768704886705823148785424678751495661259749805963787687748209642082515968572960391901652233251481036830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9651472545827021362113001551083797467824585407252446059473719808770377447925977761955757561741903954888044262412839812873939251425003212042461527681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117837343317441754933804760606634629443107782850585359500218456382663716482130025845604678297472540450797249 : Int) * (2595712500023459264449 : Int) * (9651472545827021362113001551083797467824585407252446059473719808770377447925977761955757561741903954888044262412839812873939251425003212042461527681 : Int) = (305871865018639408702465158749295866947149090228577037050012748966148351410672414776750581774343436647382033609663602337172700801 : Int) * 2091677138475235436768704886705823148785424678751495661259749805963787687748209642082515968572960391901652233251481036830401 * 4614226721846102288185281 := rfl
  have hBridge15 : (q11EdgeS000G012082F01LogP5 * (q11EdgeS000G012082F01LogY ^ 2)) = N3.frac (305871865018639408702465158749295866947149090228577037050012748966148351410672414776750581774343436647382033609663602337172700801) (9651472545827021362113001551083797467824585407252446059473719808770377447925977761955757561741903954888044262412839812873939251425003212042461527681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9651472545827021362113001551083797467824585407252446059473719808770377447925977761955757561741903954888044262412839812873939251425003212042461527681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9651472545827021362113001551083797467824585407252446059473719808770377447925977761955757561741903954888044262412839812873939251425003212042461527681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (305871865018639408702465158749295866947149090228577037050012748966148351410672414776750581774343436647382033609663602337172700801 : Int) * 9651472545827021362113001551083797467824585407252446059473719808770377447925977761955757561741903954888044262412839812873939251425003212042461527681 = (305871865018639408702465158749295866947149090228577037050012748966148351410672414776750581774343436647382033609663602337172700801 : Int) * 9651472545827021362113001551083797467824585407252446059473719808770377447925977761955757561741903954888044262412839812873939251425003212042461527681 := rfl
  have hBridge19 : (q11EdgeS000G012082F01LogP5 * (q11EdgeS000G012082F01LogY ^ 2)) = q11EdgeS000G012082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F01LogY ^ 2) 5 q11EdgeS000G012082F01LogP5 q11EdgeS000G012082F01LogP6 q11EdgeS000G012082F01LogP5_exact hBridge19
def q11EdgeS000G012082F01LogPositive : QI := ⟨((2996327230305 : Rat) / 1099511627776), ((2996327230307 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G012082F01LogPositive_exact : logPos q11EdgeS000G012082F01LogArgument q11EdgeS000G012082F01LogK = q11EdgeS000G012082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G012082F01LogArgument q11EdgeS000G012082F01LogK q11EdgeS000G012082F01LogDown q11EdgeS000G012082F01LogUp q11EdgeS000G012082F01LogY q11EdgeS000G012082F01LogH0 q11EdgeS000G012082F01LogP6 q11EdgeS000G012082F01LogPositive
    q11EdgeS000G012082F01LogDown_exact q11EdgeS000G012082F01LogUp_exact q11EdgeS000G012082F01LogY_exact q11EdgeS000G012082F01LogH0_exact q11EdgeS000G012082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F01LogDown = N3.frac (1048563492383) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G012082F01LogUp = N3.frac (32767609137) (34359738368) := rfl
  have hBridge6 : q11EdgeS000G012082F01LogY = N3.frac (-50948135393) (2148075120159) := rfl
  have hBridge7 : q11EdgeS000G012082F01LogH0 = N3.frac (805446754460164139801163690622550991292664279380807357745234374957467056215585241995779995778957420777372918570335145034703372) (805295698312965643155951381381741912282388501319325829585003675296058259783060712201768647900589750882136109801820199179704385) := rfl
  have hBridge8 : q11EdgeS000G012082F01LogP6 = N3.frac (305871865018639408702465158749295866947149090228577037050012748966148351410672414776750581774343436647382033609663602337172700801) (9651472545827021362113001551083797467824585407252446059473719808770377447925977761955757561741903954888044262412839812873939251425003212042461527681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1048563492383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048563492382 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G012082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2148075120159 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2148075120158 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-50948135393 : Int) * 1 < (0 : Int) * 2148075120159 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50948135392 rfl
  have hBridge16 : q11EdgeS000G012082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G012082F01LogY) = N3.frac (50948135393) (2148075120159) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-50948135393) (2148075120159))
  have hInt18 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (805295698312965643155951381381741912282388501319325829585003675296058259783060712201768647900589750882136109801820199179704385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1729835653917149487509858979537547293674718117911030761414679126916036966282562576635606305791378292213108400309137742029856810042974197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-50948135393 : Int) * (805446754460164139801163690622550991292664279380807357745234374957467056215585241995779995778957420777372918570335145034703372 : Int) * (1729835653917149487509858979537547293674718117911030761414679126916036966282562576635606305791378292213108400309137742029856810042974197215 : Int) = (-41036010298088869219593067808793292363425023793588151468054788135850760196408779105933668759587291174147666766172998962614359080249645196 : Int) * 2148075120159 * 805295698312965643155951381381741912282388501319325829585003675296058259783060712201768647900589750882136109801820199179704385 := rfl
  have hBridge22 : (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogH0) = N3.frac (-41036010298088869219593067808793292363425023793588151468054788135850760196408779105933668759587291174147666766172998962614359080249645196) (1729835653917149487509858979537547293674718117911030761414679126916036966282562576635606305791378292213108400309137742029856810042974197215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1729835653917149487509858979537547293674718117911030761414679126916036966282562576635606305791378292213108400309137742029856810042974197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1729835653917149487509858979537547293674718117911030761414679126916036966282562576635606305791378292213108400309137742029856810042974197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-41036010298088869219593067808793292363425023793588151468054788135850760196408779105933668759587291174147666766172998962614359080249645196 : Int) * (1729835653917149487509858979537547293674718117911030761414679126916036966282562576635606305791378292213108400309137742029856810042974197215 : Int) = (-82072020596177738439186135617586584726850047587176302936109576271701520392817558211867337519174582348295333532345997925228718160499290392 : Int) * 1 * 1729835653917149487509858979537547293674718117911030761414679126916036966282562576635606305791378292213108400309137742029856810042974197215 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogH0)) = N3.frac (-82072020596177738439186135617586584726850047587176302936109576271701520392817558211867337519174582348295333532345997925228718160499290392) (1729835653917149487509858979537547293674718117911030761414679126916036966282562576635606305791378292213108400309137742029856810042974197215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9651472545827021362113001551083797467824585407252446059473719808770377447925977761955757561741903954888044262412839812873939251425003212042461527681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20732088048588668546449945656980481622375316235018156019250676738527127038493378446350675823280613199241572994374971408303606132624430286685071501883498779621279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50948135393 : Int) * (305871865018639408702465158749295866947149090228577037050012748966148351410672414776750581774343436647382033609663602337172700801 : Int) * (20732088048588668546449945656980481622375316235018156019250676738527127038493378446350675823280613199241572994374971408303606132624430286685071501883498779621279 : Int) = (15583601191879061063218657360824364372638665424322316201354826846703446981394680733216142508830767583991737847340817725058385997232827549793 : Int) * 2148075120159 * 9651472545827021362113001551083797467824585407252446059473719808770377447925977761955757561741903954888044262412839812873939251425003212042461527681 := rfl
  have hBridge32 : ((-q11EdgeS000G012082F01LogY) * q11EdgeS000G012082F01LogP6) = N3.frac (15583601191879061063218657360824364372638665424322316201354826846703446981394680733216142508830767583991737847340817725058385997232827549793) (20732088048588668546449945656980481622375316235018156019250676738527127038493378446350675823280613199241572994374971408303606132624430286685071501883498779621279) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2148075120159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-50948135393 : Int) * (-50948135393 : Int) * (4614226721846102288185281 : Int) = (2595712500023459264449 : Int) * 2148075120159 * 2148075120159 := rfl
  have hBridge37 : (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) = N3.frac (2595712500023459264449) (4614226721846102288185281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G012082F01LogY ^ 2) = (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogY) := pow_two q11EdgeS000G012082F01LogY
  have hBridge39 : (q11EdgeS000G012082F01LogY ^ 2) = N3.frac (2595712500023459264449) (4614226721846102288185281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4614226721846102288185281 - (2595712500023459264449 : Int) * 1) * (4614226721846102288185281 : Int) = (4611631009346078828920832 : Int) * 1 * 4614226721846102288185281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G012082F01LogY ^ 2)) = N3.frac (4611631009346078828920832) (4614226721846102288185281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20732088048588668546449945656980481622375316235018156019250676738527127038493378446350675823280613199241572994374971408303606132624430286685071501883498779621279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4614226721846102288185281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20720425305653969846291097641190906000729008948383544861036125552222422507618493952955308723111875047183486682577260608281175405064222185869879703498441766207488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4611631009346078828920832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (15583601191879061063218657360824364372638665424322316201354826846703446981394680733216142508830767583991737847340817725058385997232827549793 : Int) * 4614226721846102288185281 * (20720425305653969846291097641190906000729008948383544861036125552222422507618493952955308723111875047183486682577260608281175405064222185869879703498441766207488 : Int) = (15583601191879061063218657360824364372638665424322316201354826846703446981394680733216142508830767583991737847340817725058385997232827549793 : Int) * 20732088048588668546449945656980481622375316235018156019250676738527127038493378446350675823280613199241572994374971408303606132624430286685071501883498779621279 * (4611631009346078828920832 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G012082F01LogY) * q11EdgeS000G012082F01LogP6) / ((1 : Rat) - (q11EdgeS000G012082F01LogY ^ 2))) = N3.frac (15583601191879061063218657360824364372638665424322316201354826846703446981394680733216142508830767583991737847340817725058385997232827549793) (20720425305653969846291097641190906000729008948383544861036125552222422507618493952955308723111875047183486682577260608281175405064222185869879703498441766207488) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20720425305653969846291097641190906000729008948383544861036125552222422507618493952955308723111875047183486682577260608281175405064222185869879703498441766207488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10360212652826984923145548820595453000364504474191772430518062776111211253809246976477654361555937523591743341288630304140587702532111092934939851749220883103744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (15583601191879061063218657360824364372638665424322316201354826846703446981394680733216142508830767583991737847340817725058385997232827549793 : Int) * (10360212652826984923145548820595453000364504474191772430518062776111211253809246976477654361555937523591743341288630304140587702532111092934939851749220883103744 : Int) = (15583601191879061063218657360824364372638665424322316201354826846703446981394680733216142508830767583991737847340817725058385997232827549793 : Int) * 1 * 20720425305653969846291097641190906000729008948383544861036125552222422507618493952955308723111875047183486682577260608281175405064222185869879703498441766207488 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G012082F01LogY) * q11EdgeS000G012082F01LogP6) / ((1 : Rat) - (q11EdgeS000G012082F01LogY ^ 2)))) = N3.frac (15583601191879061063218657360824364372638665424322316201354826846703446981394680733216142508830767583991737847340817725058385997232827549793) (10360212652826984923145548820595453000364504474191772430518062776111211253809246976477654361555937523591743341288630304140587702532111092934939851749220883103744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G012082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G012082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G012082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G012082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((32767609137 : Int) * 1099511627776 - (1048563492383 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G012082F01LogUp - q11EdgeS000G012082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048563492383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1048563492383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1048563492383 : Int) = (1 : Int) * 1099511627776 * (1048563492383 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G012082F01LogUp - q11EdgeS000G012082F01LogDown) / q11EdgeS000G012082F01LogDown) = N3.frac (1) (1048563492383) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1729835653917149487509858979537547293674718117911030761414679126916036966282562576635606305791378292213108400309137742029856810042974197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10360212652826984923145548820595453000364504474191772430518062776111211253809246976477654361555937523591743341288630304140587702532111092934939851749220883103744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (362607442848944472310094208720840855012757656596712035068132197163892393883323644176717902654457813325711016945102060644920569588623888252722894811222730908631040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-82072020596177738439186135617586584726850047587176302936109576271701520392817558211867337519174582348295333532345997925228718160499290392 : Int) * 10360212652826984923145548820595453000364504474191772430518062776111211253809246976477654361555937523591743341288630304140587702532111092934939851749220883103744 - (15583601191879061063218657360824364372638665424322316201354826846703446981394680733216142508830767583991737847340817725058385997232827549793 : Int) * 1729835653917149487509858979537547293674718117911030761414679126916036966282562576635606305791378292213108400309137742029856810042974197215) * (362607442848944472310094208720840855012757656596712035068132197163892393883323644176717902654457813325711016945102060644920569588623888252722894811222730908631040 : Int) = (-17203903417319241556760591478319643782647359526263049296590064813747909751452602458284523375614197355912082694023095701290770447656509659861365639124235470890307 : Int) * 1729835653917149487509858979537547293674718117911030761414679126916036966282562576635606305791378292213108400309137742029856810042974197215 * 10360212652826984923145548820595453000364504474191772430518062776111211253809246976477654361555937523591743341288630304140587702532111092934939851749220883103744 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082F01LogY) * q11EdgeS000G012082F01LogP6) / ((1 : Rat) - (q11EdgeS000G012082F01LogY ^ 2))))) = N3.frac (-17203903417319241556760591478319643782647359526263049296590064813747909751452602458284523375614197355912082694023095701290770447656509659861365639124235470890307) (362607442848944472310094208720840855012757656596712035068132197163892393883323644176717902654457813325711016945102060644920569588623888252722894811222730908631040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G012082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (362607442848944472310094208720840855012757656596712035068132197163892393883323644176717902654457813325711016945102060644920569588623888252722894811222730908631040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (34580940518278548460969372627338490964198842677756503588498325077428092373211254518195905938573628742762662596235471786968285521376026940605439644930146304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-17203903417319241556760591478319643782647359526263049296590064813747909751452602458284523375614197355912082694023095701290770447656509659861365639124235470890307 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 362607442848944472310094208720840855012757656596712035068132197163892393883323644176717902654457813325711016945102060644920569588623888252722894811222730908631040) * (34580940518278548460969372627338490964198842677756503588498325077428092373211254518195905938573628742762662596235471786968285521376026940605439644930146304000000000000000000000 : Int) = (94238033602320691433753622047092371143276598414759446548794241252514675530627311220907135456631742334777320149979559100244096745643092237752740463624253174333161220247015857197 : Int) * 362607442848944472310094208720840855012757656596712035068132197163892393883323644176717902654457813325711016945102060644920569588623888252722894811222730908631040 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082F01LogY) * q11EdgeS000G012082F01LogP6) / ((1 : Rat) - (q11EdgeS000G012082F01LogY ^ 2))))) + ((q11EdgeS000G012082F01LogK : Rat) * L2.lo)) = N3.frac (94238033602320691433753622047092371143276598414759446548794241252514675530627311220907135456631742334777320149979559100244096745643092237752740463624253174333161220247015857197) (34580940518278548460969372627338490964198842677756503588498325077428092373211254518195905938573628742762662596235471786968285521376026940605439644930146304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1729835653917149487509858979537547293674718117911030761414679126916036966282562576635606305791378292213108400309137742029856810042974197215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10360212652826984923145548820595453000364504474191772430518062776111211253809246976477654361555937523591743341288630304140587702532111092934939851749220883103744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (120869147616314824103364736240280285004252552198904011689377399054630797961107881392239300884819271108570338981700686881640189862874629417574298270407576969543680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-82072020596177738439186135617586584726850047587176302936109576271701520392817558211867337519174582348295333532345997925228718160499290392 : Int) * 10360212652826984923145548820595453000364504474191772430518062776111211253809246976477654361555937523591743341288630304140587702532111092934939851749220883103744 + (15583601191879061063218657360824364372638665424322316201354826846703446981394680733216142508830767583991737847340817725058385997232827549793 : Int) * 1729835653917149487509858979537547293674718117911030761414679126916036966282562576635606305791378292213108400309137742029856810042974197215) * (120869147616314824103364736240280285004252552198904011689377399054630797961107881392239300884819271108570338981700686881640189862874629417574298270407576969543680 : Int) = (-5734634472439747185223246464962703169407351170335114596835119411348449205785921526338427362305523234862317572801647323470449599447550806369092873105979180801599 : Int) * 1729835653917149487509858979537547293674718117911030761414679126916036966282562576635606305791378292213108400309137742029856810042974197215 * 10360212652826984923145548820595453000364504474191772430518062776111211253809246976477654361555937523591743341288630304140587702532111092934939851749220883103744 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082F01LogY) * q11EdgeS000G012082F01LogP6) / ((1 : Rat) - (q11EdgeS000G012082F01LogY ^ 2))))) = N3.frac (-5734634472439747185223246464962703169407351170335114596835119411348449205785921526338427362305523234862317572801647323470449599447550806369092873105979180801599) (120869147616314824103364736240280285004252552198904011689377399054630797961107881392239300884819271108570338981700686881640189862874629417574298270407576969543680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (120869147616314824103364736240280285004252552198904011689377399054630797961107881392239300884819271108570338981700686881640189862874629417574298270407576969543680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048563492383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (120869147616314824103364736240280285004252552198904011689377399054630797961107881392239300884819271108570338981700686881640189862874629417574298270407576969543680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5734634472439747185223246464962703169407351170335114596835119411348449205785921526338427362305523234862317572801647323470449599447550806369092873105979180801599 : Int) * 1048563492383 + (1 : Int) * 120869147616314824103364736240280285004252552198904011689377399054630797961107881392239300884819271108570338981700686881640189862874629417574298270407576969543680) * (120869147616314824103364736240280285004252552198904011689377399054630797961107881392239300884819271108570338981700686881640189862874629417574298270407576969543680 : Int) = (-5734634472324476008518797590801861398047379115754576849775585076001233294308577144539861955869087099414961914502385153609319935184142016574998971039783332568639 : Int) * 120869147616314824103364736240280285004252552198904011689377399054630797961107881392239300884819271108570338981700686881640189862874629417574298270407576969543680 * 1048563492383 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082F01LogY) * q11EdgeS000G012082F01LogP6) / ((1 : Rat) - (q11EdgeS000G012082F01LogY ^ 2))))) + ((q11EdgeS000G012082F01LogUp - q11EdgeS000G012082F01LogDown) / q11EdgeS000G012082F01LogDown)) = N3.frac (-5734634472324476008518797590801861398047379115754576849775585076001233294308577144539861955869087099414961914502385153609319935184142016574998971039783332568639) (120869147616314824103364736240280285004252552198904011689377399054630797961107881392239300884819271108570338981700686881640189862874629417574298270407576969543680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G012082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (120869147616314824103364736240280285004252552198904011689377399054630797961107881392239300884819271108570338981700686881640189862874629417574298270407576969543680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11526980172759516153656457542446163654732947559252167862832775025809364124403751506065301979524542914254220865411823928989428507125342313535146548310048768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5734634472324476008518797590801861398047379115754576849775585076001233294308577144539861955869087099414961914502385153609319935184142016574998971039783332568639 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 120869147616314824103364736240280285004252552198904011689377399054630797961107881392239300884819271108570338981700686881640189862874629417574298270407576969543680) * (11526980172759516153656457542446163654732947559252167862832775025809364124403751506065301979524542914254220865411823928989428507125342313535146548310048768000000000000000000000 : Int) = (31412677867451223594063155123196574500944443499483448550249705103813786255544981470777502434071575455306011870606213668973960704850483027002151071173732439406425799562525428721 : Int) * 120869147616314824103364736240280285004252552198904011689377399054630797961107881392239300884819271108570338981700686881640189862874629417574298270407576969543680 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082F01LogY) * q11EdgeS000G012082F01LogP6) / ((1 : Rat) - (q11EdgeS000G012082F01LogY ^ 2))))) + ((q11EdgeS000G012082F01LogUp - q11EdgeS000G012082F01LogDown) / q11EdgeS000G012082F01LogDown)) + ((q11EdgeS000G012082F01LogK : Rat) * L2.hi)) = N3.frac (31412677867451223594063155123196574500944443499483448550249705103813786255544981470777502434071575455306011870606213668973960704850483027002151071173732439406425799562525428721) (11526980172759516153656457542446163654732947559252167862832775025809364124403751506065301979524542914254220865411823928989428507125342313535146548310048768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (34580940518278548460969372627338490964198842677756503588498325077428092373211254518195905938573628742762662596235471786968285521376026940605439644930146304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2996327230305 : Int) * 34580940518278548460969372627338490964198842677756503588498325077428092373211254518195905938573628742762662596235471786968285521376026940605439644930146304000000000000000000000 ≤ (94238033602320691433753622047092371143276598414759446548794241252514675530627311220907135456631742334777320149979559100244096745643092237752740463624253174333161220247015857197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21494152940183566827792769099395647291846229811641776265619252584738873741398362937869595586633881645657780394528822597796906892266356253975613880636653889634853953157434703872 rfl
  have hInt115 : (94238033602320691433753622047092371143276598414759446548794241252514675530627311220907135456631742334777320149979559100244096745643092237752740463624253174333161220247015857197 : Int) * 1099511627776 < ((2996327230305 : Int)+1) * 34580940518278548460969372627338490964198842677756503588498325077428092373211254518195905938573628742762662596235471786968285521376026940605439644930146304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13086787578094981633176603527942843672352612866114727322879072492689218631812891580326310351939747097104882201706649189171378629109670686629825764293492414365146046842565296127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082F01LogY) * q11EdgeS000G012082F01LogP6) / ((1 : Rat) - (q11EdgeS000G012082F01LogY ^ 2))))) + ((q11EdgeS000G012082F01LogK : Rat) * L2.lo))) = N3.frac (2996327230305) 1099511627776 := root129_rdn_cert (2996327230305 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11526980172759516153656457542446163654732947559252167862832775025809364124403751506065301979524542914254220865411823928989428507125342313535146548310048768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2996327230307 : Int)-1) * 11526980172759516153656457542446163654732947559252167862832775025809364124403751506065301979524542914254220865411823928989428507125342313535146548310048768000000000000000000000 < (31412677867451223594063155123196574500944443499483448550249705103813786255544981470777502434071575455306011870606213668973960704850483027002151071173732439406425799562525428721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7724796501196996463062470259504693161917373587088477634891518590264909077807837327567259138334194819611891860991622039337571422082973036028135376026955103154642822418971754495 rfl
  have hInt119 : (31412677867451223594063155123196574500944443499483448550249705103813786255544981470777502434071575455306011870606213668973960704850483027002151071173732439406425799562525428721 : Int) * 1099511627776 ≤ (2996327230307 : Int) * 11526980172759516153656457542446163654732947559252167862832775025809364124403751506065301979524542914254220865411823928989428507125342313535146548310048768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3802183671562519690593987282941470492815573972163690227941256435544455046595914178498042841190348094642329004420201889651857085042369277507011172283093664845357177581028245504 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082F01LogY) * q11EdgeS000G012082F01LogP6) / ((1 : Rat) - (q11EdgeS000G012082F01LogY ^ 2))))) + ((q11EdgeS000G012082F01LogUp - q11EdgeS000G012082F01LogDown) / q11EdgeS000G012082F01LogDown)) + ((q11EdgeS000G012082F01LogK : Rat) * L2.hi))) = N3.frac (2996327230307) 1099511627776 := root129_rup_cert (2996327230307 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G012082F01LogPositive.lo = N3.frac (2996327230305) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G012082F01LogPositive.hi = N3.frac (2996327230307) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2996327230305 : Int) * 1099511627776 = (2996327230305 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082F01LogY) * q11EdgeS000G012082F01LogP6) / ((1 : Rat) - (q11EdgeS000G012082F01LogY ^ 2))))) + ((q11EdgeS000G012082F01LogK : Rat) * L2.lo))) = q11EdgeS000G012082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2996327230307 : Int) * 1099511627776 = (2996327230307 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G012082F01LogY * q11EdgeS000G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082F01LogY) * q11EdgeS000G012082F01LogP6) / ((1 : Rat) - (q11EdgeS000G012082F01LogY ^ 2))))) + ((q11EdgeS000G012082F01LogUp - q11EdgeS000G012082F01LogDown) / q11EdgeS000G012082F01LogDown)) + ((q11EdgeS000G012082F01LogK : Rat) * L2.hi))) = q11EdgeS000G012082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G012082F01LogValue : QI := ⟨((2996327230305 : Rat) / 1099511627776), ((2996327230307 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G012082F01LogValue_exact : logI q11EdgeS000G012082F01LogArgument = q11EdgeS000G012082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G012082F01LogArgument q11EdgeS000G012082F01LogK q11EdgeS000G012082F01LogPositive q11EdgeS000G012082F01LogValue q11EdgeS000G012082F01LogK_exact q11EdgeS000G012082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F01LogArgument = N3.frac (23845956922756391127692252131868014479228761) (1562787274117795418332975970135994025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562787274117795418332975970135994025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562787274117795418332975970135994024999999 rfl
  have hInt7 : (0 : Int) * 1562787274117795418332975970135994025000000 < (23845956922756391127692252131868014479228761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23845956922756391127692252131868014479228760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G012082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082F01LogPositive.lo = N3.frac (2996327230305) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G012082F01LogPositive.hi = N3.frac (2996327230307) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G012082F01LogValue.lo = N3.frac (2996327230305) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G012082F01LogValue.hi = N3.frac (2996327230307) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2996327230305 : Int) * 1099511627776 = (2996327230305 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G012082F01LogPositive.lo = q11EdgeS000G012082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2996327230307 : Int) * 1099511627776 = (2996327230307 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G012082F01LogPositive.hi = q11EdgeS000G012082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G012082F01AtanMagnitude : Rat := ((4883155097913109158181 : Rat) / 27444716825000000000)
def q11EdgeS000G012082F01AtanReduced : Rat := ((27444716825000000000 : Rat) / 4883155097913109158181)
def q11EdgeS000G012082F01AtanRatio : Rat := ((27444716825000000000 : Rat) / 4883155097913109158181)
def q11EdgeS000G012082F01AtanDown : Rat := ((6179567239 : Rat) / 1099511627776)
def q11EdgeS000G012082F01AtanUp : Rat := ((772445905 : Rat) / 137438953472)
def q11EdgeS000G012082F01AtanIndex : Nat := 0
theorem q11EdgeS000G012082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G012082F01AtanArgument = q11EdgeS000G012082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G012082F01AtanArgument = N3.frac (4883155097913109158181) (27444716825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt5 : (0 : Int) * 27444716825000000000 ≤ (4883155097913109158181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4883155097913109158181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G012082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G012082F01AtanMagnitude = N3.frac (4883155097913109158181) (27444716825000000000) := rfl
  have hInt8 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4883155097913109158181 : Int) * 27444716825000000000 = (4883155097913109158181 : Int) * 27444716825000000000 := rfl
  have hBridge11 : q11EdgeS000G012082F01AtanArgument = q11EdgeS000G012082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G012082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G012082F01AtanMagnitude = q11EdgeS000G012082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G012082F01AtanMagnitude = N3.frac (4883155097913109158181) (27444716825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt5 : (1 : Int) * 27444716825000000000 < (4883155097913109158181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4855710381088109158180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G012082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4883155097913109158181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4883155097913109158181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27444716825000000000 * (4883155097913109158181 : Int) = (27444716825000000000 : Int) * 1 * (4883155097913109158181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G012082F01AtanMagnitude) = N3.frac (27444716825000000000) (4883155097913109158181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G012082F01AtanReduced = N3.frac (27444716825000000000) (4883155097913109158181) := rfl
  have hInt14 : (4883155097913109158181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4883155097913109158181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27444716825000000000 : Int) * 4883155097913109158181 = (27444716825000000000 : Int) * 4883155097913109158181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G012082F01AtanMagnitude) = q11EdgeS000G012082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G012082F01AtanIndex_exact : atIdx q11EdgeS000G012082F01AtanReduced = q11EdgeS000G012082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G012082F01AtanReduced = N3.frac (27444716825000000000) (4883155097913109158181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4883155097913109158181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4883155097913109158180 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (27444716825000000000 : Int) * 8 < (1 : Int) * 4883155097913109158181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4663597363313109158180 rfl
  have hBridge13 : q11EdgeS000G012082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G012082F01AtanIndex]
theorem q11EdgeS000G012082F01AtanRatio_exact : (q11EdgeS000G012082F01AtanReduced - (q11EdgeS000G012082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G012082F01AtanReduced * ((q11EdgeS000G012082F01AtanIndex : Rat) / 4)) = q11EdgeS000G012082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G012082F01AtanReduced = N3.frac (27444716825000000000) (4883155097913109158181) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G012082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G012082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G012082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G012082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4883155097913109158181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4883155097913109158181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27444716825000000000 : Int) * 1 - (0 : Int) * 4883155097913109158181) * (4883155097913109158181 : Int) = (27444716825000000000 : Int) * 4883155097913109158181 * 1 := rfl
  have hBridge16 : (q11EdgeS000G012082F01AtanReduced - ((q11EdgeS000G012082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (27444716825000000000) (4883155097913109158181) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4883155097913109158181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27444716825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4883155097913109158181 * 1 := rfl
  have hBridge22 : (q11EdgeS000G012082F01AtanReduced * ((q11EdgeS000G012082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G012082F01AtanReduced * ((q11EdgeS000G012082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4883155097913109158181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4883155097913109158181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (27444716825000000000 : Int) * 1 * (4883155097913109158181 : Int) = (27444716825000000000 : Int) * 4883155097913109158181 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082F01AtanReduced - ((q11EdgeS000G012082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082F01AtanReduced * ((q11EdgeS000G012082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27444716825000000000) (4883155097913109158181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G012082F01AtanRatio = N3.frac (27444716825000000000) (4883155097913109158181) := rfl
  have hInt35 : (4883155097913109158181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4883155097913109158181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (27444716825000000000 : Int) * 4883155097913109158181 = (27444716825000000000 : Int) * 4883155097913109158181 := rfl
  have hBridge38 : ((q11EdgeS000G012082F01AtanReduced - ((q11EdgeS000G012082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082F01AtanReduced * ((q11EdgeS000G012082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G012082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G012082F01AtanDown_exact : rdn q11EdgeS000G012082F01AtanRatio = q11EdgeS000G012082F01AtanDown := by
  have hBridge1 : q11EdgeS000G012082F01AtanRatio = N3.frac (27444716825000000000) (4883155097913109158181) := rfl
  have hInt2 : 0 < (4883155097913109158181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6179567239 : Int) * 4883155097913109158181 ≤ (27444716825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4087437908673823567741 rfl
  have hInt4 : (27444716825000000000 : Int) * 1099511627776 < ((6179567239 : Int)+1) * 4883155097913109158181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795717189239285590439 rfl
  have hBridge5 : (rdn q11EdgeS000G012082F01AtanRatio) = N3.frac (6179567239) 1099511627776 := root129_rdn_cert (6179567239 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082F01AtanDown = N3.frac (6179567239) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6179567239 : Int) * 1099511627776 = (6179567239 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G012082F01AtanRatio) = q11EdgeS000G012082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G012082F01AtanUp_exact : rup q11EdgeS000G012082F01AtanRatio = q11EdgeS000G012082F01AtanUp := by
  have hBridge1 : q11EdgeS000G012082F01AtanRatio = N3.frac (27444716825000000000) (4883155097913109158181) := rfl
  have hInt2 : 0 < (4883155097913109158181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6179567240 : Int)-1) * 4883155097913109158181 < (27444716825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4087437908673823567740 rfl
  have hInt4 : (27444716825000000000 : Int) * 1099511627776 ≤ (6179567240 : Int) * 4883155097913109158181 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795717189239285590440 rfl
  have hBridge5 : (rup q11EdgeS000G012082F01AtanRatio) = N3.frac (6179567240) 1099511627776 := root129_rup_cert (6179567240 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082F01AtanUp = N3.frac (772445905) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6179567240 : Int) * 137438953472 = (772445905 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G012082F01AtanRatio) = q11EdgeS000G012082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G012082F01AtanH0 : Rat := ((8947401619417985303079269379981414184722566385309753920258031798181074813115315640060527294336992237088808358017177927597173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G012082F01AtanH1 : Rat := ((2467018270362739583682267706759166423840738625403932999933154583221167395168464651197763485509698427 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G012082F01AtanH2 : Rat := ((1224397390403343985746522346191654694595777822782430462558502165073514764693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G012082F01AtanH3 : Rat := ((144685107458586348102681349065751068082396154837215 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G012082F01AtanH4 : Rat := ((13297840332299569023019847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G012082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082F01AtanP1 : Rat := ((38187051261322083121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G012082F01AtanP2 : Rat := ((1458250884034840499424963468698833100641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G012082F01AtanP3 : Rat := ((55686301260506698657430871503046699524370944932413560380561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G012082F01AtanP4 : Rat := ((2126495640788393834172122800195740277349468834904643420209552468527514034610881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G012082F01AtanP5 : Rat := ((81204598041764346152165207654948908567668827049059686864506864767702474761659236930009715573039601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G012082F01AtanP6 : Rat := ((3100964148075909935771722839815457282798690621361204039653902370431252336050346591131084215984589220722073759146674721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G012082F01AtanH6_exact : hsum (-q11EdgeS000G012082F01AtanDown ^ 2) 6 0 = q11EdgeS000G012082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G012082F01AtanDown = N3.frac (6179567239) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6179567239 : Int) * (6179567239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38187051261322083121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanDown) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F01AtanDown ^ 2) = (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanDown) := pow_two q11EdgeS000G012082F01AtanDown
  have hBridge8 : (q11EdgeS000G012082F01AtanDown ^ 2) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F01AtanDown ^ 2)) = N3.frac (-38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G012082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G012082F01AtanH5_exact : hsum (-q11EdgeS000G012082F01AtanDown ^ 2) 5 1 = q11EdgeS000G012082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G012082F01AtanDown = N3.frac (6179567239) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6179567239 : Int) * (6179567239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38187051261322083121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanDown) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F01AtanDown ^ 2) = (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanDown) := pow_two q11EdgeS000G012082F01AtanDown
  have hBridge8 : (q11EdgeS000G012082F01AtanDown ^ 2) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F01AtanDown ^ 2)) = N3.frac (-38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-38187051261322083121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F01AtanDown ^ 2)) * q11EdgeS000G012082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082F01AtanDown ^ 2)) * q11EdgeS000G012082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082F01AtanDown ^ 2)) * q11EdgeS000G012082F01AtanH6)) = q11EdgeS000G012082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F01AtanDown ^ 2) 5 0 q11EdgeS000G012082F01AtanH6 q11EdgeS000G012082F01AtanH5 q11EdgeS000G012082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_837c05bc58a7ad46 : q11EdgeS000G012082F01AtanH4 = N3.frac (13297840332299569023019847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G012082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F01AtanH4_exact : hsum (-q11EdgeS000G012082F01AtanDown ^ 2) 4 2 = q11EdgeS000G012082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G012082F01AtanDown = N3.frac (6179567239) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6179567239 : Int) * (6179567239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38187051261322083121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanDown) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F01AtanDown ^ 2) = (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanDown) := pow_two q11EdgeS000G012082F01AtanDown
  have hBridge8 : (q11EdgeS000G012082F01AtanDown ^ 2) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F01AtanDown ^ 2)) = N3.frac (-38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F01AtanH4 = N3.frac (13297840332299569023019847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_837c05bc58a7ad46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-38187051261322083121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-38187051261322083121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F01AtanDown ^ 2)) * q11EdgeS000G012082F01AtanH5) = N3.frac (-38187051261322083121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-38187051261322083121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297840332299569023019847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082F01AtanDown ^ 2)) * q11EdgeS000G012082F01AtanH5)) = N3.frac (13297840332299569023019847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297840332299569023019847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297840332299569023019847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082F01AtanDown ^ 2)) * q11EdgeS000G012082F01AtanH5)) = q11EdgeS000G012082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F01AtanDown ^ 2) 4 1 q11EdgeS000G012082F01AtanH5 q11EdgeS000G012082F01AtanH4 q11EdgeS000G012082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0e7c17a986fafa54 : q11EdgeS000G012082F01AtanH3 = N3.frac (144685107458586348102681349065751068082396154837215) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G012082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F01AtanH3_exact : hsum (-q11EdgeS000G012082F01AtanDown ^ 2) 3 3 = q11EdgeS000G012082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G012082F01AtanDown = N3.frac (6179567239) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6179567239 : Int) * (6179567239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38187051261322083121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanDown) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F01AtanDown ^ 2) = (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanDown) := pow_two q11EdgeS000G012082F01AtanDown
  have hBridge8 : (q11EdgeS000G012082F01AtanDown ^ 2) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F01AtanDown ^ 2)) = N3.frac (-38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F01AtanH3 = N3.frac (144685107458586348102681349065751068082396154837215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0e7c17a986fafa54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F01AtanH4 = N3.frac (13297840332299569023019847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_837c05bc58a7ad46
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-38187051261322083121 : Int) * (13297840332299569023019847 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-507805310434399926207053308707266220166702487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F01AtanDown ^ 2)) * q11EdgeS000G012082F01AtanH4) = N3.frac (-507805310434399926207053308707266220166702487) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-507805310434399926207053308707266220166702487 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144685107458586348102681349065751068082396154837215 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082F01AtanDown ^ 2)) * q11EdgeS000G012082F01AtanH4)) = N3.frac (144685107458586348102681349065751068082396154837215) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144685107458586348102681349065751068082396154837215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144685107458586348102681349065751068082396154837215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082F01AtanDown ^ 2)) * q11EdgeS000G012082F01AtanH4)) = q11EdgeS000G012082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F01AtanDown ^ 2) 3 2 q11EdgeS000G012082F01AtanH4 q11EdgeS000G012082F01AtanH3 q11EdgeS000G012082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_99e1c5cebe15fbbc : q11EdgeS000G012082F01AtanH2 = N3.frac (1224397390403343985746522346191654694595777822782430462558502165073514764693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G012082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F01AtanH2_exact : hsum (-q11EdgeS000G012082F01AtanDown ^ 2) 2 4 = q11EdgeS000G012082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G012082F01AtanDown = N3.frac (6179567239) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6179567239 : Int) * (6179567239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38187051261322083121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanDown) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F01AtanDown ^ 2) = (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanDown) := pow_two q11EdgeS000G012082F01AtanDown
  have hBridge8 : (q11EdgeS000G012082F01AtanDown ^ 2) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F01AtanDown ^ 2)) = N3.frac (-38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F01AtanH2 = N3.frac (1224397390403343985746522346191654694595777822782430462558502165073514764693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99e1c5cebe15fbbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F01AtanH3 = N3.frac (144685107458586348102681349065751068082396154837215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0e7c17a986fafa54
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-38187051261322083121 : Int) * (144685107458586348102681349065751068082396154837215 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-5525097615270930940564364637567374533703550474695083954186484454148015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F01AtanDown ^ 2)) * q11EdgeS000G012082F01AtanH3) = N3.frac (-5525097615270930940564364637567374533703550474695083954186484454148015) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-5525097615270930940564364637567374533703550474695083954186484454148015 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224397390403343985746522346191654694595777822782430462558502165073514764693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082F01AtanDown ^ 2)) * q11EdgeS000G012082F01AtanH3)) = N3.frac (1224397390403343985746522346191654694595777822782430462558502165073514764693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224397390403343985746522346191654694595777822782430462558502165073514764693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224397390403343985746522346191654694595777822782430462558502165073514764693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082F01AtanDown ^ 2)) * q11EdgeS000G012082F01AtanH3)) = q11EdgeS000G012082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F01AtanDown ^ 2) 2 3 q11EdgeS000G012082F01AtanH3 q11EdgeS000G012082F01AtanH2 q11EdgeS000G012082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ffdf11609b70ab8c : q11EdgeS000G012082F01AtanH1 = N3.frac (2467018270362739583682267706759166423840738625403932999933154583221167395168464651197763485509698427) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G012082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F01AtanH1_exact : hsum (-q11EdgeS000G012082F01AtanDown ^ 2) 1 5 = q11EdgeS000G012082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G012082F01AtanDown = N3.frac (6179567239) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6179567239 : Int) * (6179567239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38187051261322083121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanDown) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F01AtanDown ^ 2) = (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanDown) := pow_two q11EdgeS000G012082F01AtanDown
  have hBridge8 : (q11EdgeS000G012082F01AtanDown ^ 2) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F01AtanDown ^ 2)) = N3.frac (-38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F01AtanH1 = N3.frac (2467018270362739583682267706759166423840738625403932999933154583221167395168464651197763485509698427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ffdf11609b70ab8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F01AtanH2 = N3.frac (1224397390403343985746522346191654694595777822782430462558502165073514764693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99e1c5cebe15fbbc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-38187051261322083121 : Int) * (1224397390403343985746522346191654694595777822782430462558502165073514764693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-46756125911561483982363866666268525385097918000949355678473813496388108175184078757724902046853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F01AtanDown ^ 2)) * q11EdgeS000G012082F01AtanH2) = N3.frac (-46756125911561483982363866666268525385097918000949355678473813496388108175184078757724902046853) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-46756125911561483982363866666268525385097918000949355678473813496388108175184078757724902046853 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467018270362739583682267706759166423840738625403932999933154583221167395168464651197763485509698427 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082F01AtanDown ^ 2)) * q11EdgeS000G012082F01AtanH2)) = N3.frac (2467018270362739583682267706759166423840738625403932999933154583221167395168464651197763485509698427) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467018270362739583682267706759166423840738625403932999933154583221167395168464651197763485509698427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467018270362739583682267706759166423840738625403932999933154583221167395168464651197763485509698427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082F01AtanDown ^ 2)) * q11EdgeS000G012082F01AtanH2)) = q11EdgeS000G012082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F01AtanDown ^ 2) 1 4 q11EdgeS000G012082F01AtanH2 q11EdgeS000G012082F01AtanH1 q11EdgeS000G012082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b1455b8b8ab05a6b : q11EdgeS000G012082F01AtanH0 = N3.frac (8947401619417985303079269379981414184722566385309753920258031798181074813115315640060527294336992237088808358017177927597173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G012082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F01AtanH0_exact : hsum (-q11EdgeS000G012082F01AtanDown ^ 2) 0 6 = q11EdgeS000G012082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G012082F01AtanDown = N3.frac (6179567239) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6179567239 : Int) * (6179567239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38187051261322083121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanDown) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082F01AtanDown ^ 2) = (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanDown) := pow_two q11EdgeS000G012082F01AtanDown
  have hBridge8 : (q11EdgeS000G012082F01AtanDown ^ 2) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082F01AtanDown ^ 2)) = N3.frac (-38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082F01AtanH0 = N3.frac (8947401619417985303079269379981414184722566385309753920258031798181074813115315640060527294336992237088808358017177927597173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b1455b8b8ab05a6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082F01AtanH1 = N3.frac (2467018270362739583682267706759166423840738625403932999933154583221167395168464651197763485509698427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ffdf11609b70ab8c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-38187051261322083121 : Int) * (2467018270362739583682267706759166423840738625403932999933154583221167395168464651197763485509698427 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-94208153152960078490551009021959829864186843505551700202872232269197173039099331193854778685348836596132868392136950667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082F01AtanDown ^ 2)) * q11EdgeS000G012082F01AtanH1) = N3.frac (-94208153152960078490551009021959829864186843505551700202872232269197173039099331193854778685348836596132868392136950667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-94208153152960078490551009021959829864186843505551700202872232269197173039099331193854778685348836596132868392136950667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947401619417985303079269379981414184722566385309753920258031798181074813115315640060527294336992237088808358017177927597173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082F01AtanDown ^ 2)) * q11EdgeS000G012082F01AtanH1)) = N3.frac (8947401619417985303079269379981414184722566385309753920258031798181074813115315640060527294336992237088808358017177927597173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947401619417985303079269379981414184722566385309753920258031798181074813115315640060527294336992237088808358017177927597173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947401619417985303079269379981414184722566385309753920258031798181074813115315640060527294336992237088808358017177927597173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082F01AtanDown ^ 2)) * q11EdgeS000G012082F01AtanH1)) = q11EdgeS000G012082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082F01AtanDown ^ 2) 0 5 q11EdgeS000G012082F01AtanH1 q11EdgeS000G012082F01AtanH0 q11EdgeS000G012082F01AtanH1_exact hBridge33
theorem q11EdgeS000G012082F01AtanP0_exact : (q11EdgeS000G012082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G012082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G012082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_aef1786124e8d36a : q11EdgeS000G012082F01AtanP1 = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G012082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F01AtanP1_exact : (q11EdgeS000G012082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G012082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G012082F01AtanP1 = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aef1786124e8d36a
  have hBridge2 : q11EdgeS000G012082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082F01AtanDown = N3.frac (6179567239) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6179567239 : Int) * (6179567239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38187051261322083121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanDown) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F01AtanDown ^ 2) = (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanDown) := pow_two q11EdgeS000G012082F01AtanDown
  have hBridge10 : (q11EdgeS000G012082F01AtanDown ^ 2) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (38187051261322083121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38187051261322083121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F01AtanP0 * (q11EdgeS000G012082F01AtanDown ^ 2)) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38187051261322083121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (38187051261322083121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F01AtanP0 * (q11EdgeS000G012082F01AtanDown ^ 2)) = q11EdgeS000G012082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F01AtanDown ^ 2) 0 q11EdgeS000G012082F01AtanP0 q11EdgeS000G012082F01AtanP1 q11EdgeS000G012082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c938dd47042dae98 : q11EdgeS000G012082F01AtanP2 = N3.frac (1458250884034840499424963468698833100641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G012082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F01AtanP2_exact : (q11EdgeS000G012082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G012082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G012082F01AtanP2 = N3.frac (1458250884034840499424963468698833100641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c938dd47042dae98
  have hBridge2 : q11EdgeS000G012082F01AtanP1 = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aef1786124e8d36a
  have hBridge3 : q11EdgeS000G012082F01AtanDown = N3.frac (6179567239) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6179567239 : Int) * (6179567239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38187051261322083121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanDown) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F01AtanDown ^ 2) = (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanDown) := pow_two q11EdgeS000G012082F01AtanDown
  have hBridge10 : (q11EdgeS000G012082F01AtanDown ^ 2) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38187051261322083121 : Int) * (38187051261322083121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1458250884034840499424963468698833100641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F01AtanP1 * (q11EdgeS000G012082F01AtanDown ^ 2)) = N3.frac (1458250884034840499424963468698833100641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1458250884034840499424963468698833100641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1458250884034840499424963468698833100641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F01AtanP1 * (q11EdgeS000G012082F01AtanDown ^ 2)) = q11EdgeS000G012082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F01AtanDown ^ 2) 1 q11EdgeS000G012082F01AtanP1 q11EdgeS000G012082F01AtanP2 q11EdgeS000G012082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b8c248975347883b : q11EdgeS000G012082F01AtanP3 = N3.frac (55686301260506698657430871503046699524370944932413560380561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G012082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F01AtanP3_exact : (q11EdgeS000G012082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G012082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G012082F01AtanP3 = N3.frac (55686301260506698657430871503046699524370944932413560380561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b8c248975347883b
  have hBridge2 : q11EdgeS000G012082F01AtanP2 = N3.frac (1458250884034840499424963468698833100641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c938dd47042dae98
  have hBridge3 : q11EdgeS000G012082F01AtanDown = N3.frac (6179567239) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6179567239 : Int) * (6179567239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38187051261322083121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanDown) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F01AtanDown ^ 2) = (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanDown) := pow_two q11EdgeS000G012082F01AtanDown
  have hBridge10 : (q11EdgeS000G012082F01AtanDown ^ 2) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1458250884034840499424963468698833100641 : Int) * (38187051261322083121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (55686301260506698657430871503046699524370944932413560380561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F01AtanP2 * (q11EdgeS000G012082F01AtanDown ^ 2)) = N3.frac (55686301260506698657430871503046699524370944932413560380561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55686301260506698657430871503046699524370944932413560380561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (55686301260506698657430871503046699524370944932413560380561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F01AtanP2 * (q11EdgeS000G012082F01AtanDown ^ 2)) = q11EdgeS000G012082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F01AtanDown ^ 2) 2 q11EdgeS000G012082F01AtanP2 q11EdgeS000G012082F01AtanP3 q11EdgeS000G012082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3166e5e69f62ceb3 : q11EdgeS000G012082F01AtanP4 = N3.frac (2126495640788393834172122800195740277349468834904643420209552468527514034610881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G012082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F01AtanP4_exact : (q11EdgeS000G012082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G012082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G012082F01AtanP4 = N3.frac (2126495640788393834172122800195740277349468834904643420209552468527514034610881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3166e5e69f62ceb3
  have hBridge2 : q11EdgeS000G012082F01AtanP3 = N3.frac (55686301260506698657430871503046699524370944932413560380561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b8c248975347883b
  have hBridge3 : q11EdgeS000G012082F01AtanDown = N3.frac (6179567239) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6179567239 : Int) * (6179567239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38187051261322083121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanDown) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F01AtanDown ^ 2) = (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanDown) := pow_two q11EdgeS000G012082F01AtanDown
  have hBridge10 : (q11EdgeS000G012082F01AtanDown ^ 2) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55686301260506698657430871503046699524370944932413560380561 : Int) * (38187051261322083121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2126495640788393834172122800195740277349468834904643420209552468527514034610881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F01AtanP3 * (q11EdgeS000G012082F01AtanDown ^ 2)) = N3.frac (2126495640788393834172122800195740277349468834904643420209552468527514034610881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2126495640788393834172122800195740277349468834904643420209552468527514034610881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2126495640788393834172122800195740277349468834904643420209552468527514034610881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F01AtanP3 * (q11EdgeS000G012082F01AtanDown ^ 2)) = q11EdgeS000G012082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F01AtanDown ^ 2) 3 q11EdgeS000G012082F01AtanP3 q11EdgeS000G012082F01AtanP4 q11EdgeS000G012082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_80c16c7e499c5420 : q11EdgeS000G012082F01AtanP5 = N3.frac (81204598041764346152165207654948908567668827049059686864506864767702474761659236930009715573039601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G012082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F01AtanP5_exact : (q11EdgeS000G012082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G012082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G012082F01AtanP5 = N3.frac (81204598041764346152165207654948908567668827049059686864506864767702474761659236930009715573039601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_80c16c7e499c5420
  have hBridge2 : q11EdgeS000G012082F01AtanP4 = N3.frac (2126495640788393834172122800195740277349468834904643420209552468527514034610881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3166e5e69f62ceb3
  have hBridge3 : q11EdgeS000G012082F01AtanDown = N3.frac (6179567239) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6179567239 : Int) * (6179567239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38187051261322083121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanDown) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F01AtanDown ^ 2) = (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanDown) := pow_two q11EdgeS000G012082F01AtanDown
  have hBridge10 : (q11EdgeS000G012082F01AtanDown ^ 2) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2126495640788393834172122800195740277349468834904643420209552468527514034610881 : Int) * (38187051261322083121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (81204598041764346152165207654948908567668827049059686864506864767702474761659236930009715573039601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F01AtanP4 * (q11EdgeS000G012082F01AtanDown ^ 2)) = N3.frac (81204598041764346152165207654948908567668827049059686864506864767702474761659236930009715573039601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81204598041764346152165207654948908567668827049059686864506864767702474761659236930009715573039601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (81204598041764346152165207654948908567668827049059686864506864767702474761659236930009715573039601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F01AtanP4 * (q11EdgeS000G012082F01AtanDown ^ 2)) = q11EdgeS000G012082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F01AtanDown ^ 2) 4 q11EdgeS000G012082F01AtanP4 q11EdgeS000G012082F01AtanP5 q11EdgeS000G012082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1d694313eb778db4 : q11EdgeS000G012082F01AtanP6 = N3.frac (3100964148075909935771722839815457282798690621361204039653902370431252336050346591131084215984589220722073759146674721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G012082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F01AtanP6_exact : (q11EdgeS000G012082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G012082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G012082F01AtanP6 = N3.frac (3100964148075909935771722839815457282798690621361204039653902370431252336050346591131084215984589220722073759146674721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1d694313eb778db4
  have hBridge2 : q11EdgeS000G012082F01AtanP5 = N3.frac (81204598041764346152165207654948908567668827049059686864506864767702474761659236930009715573039601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_80c16c7e499c5420
  have hBridge3 : q11EdgeS000G012082F01AtanDown = N3.frac (6179567239) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6179567239 : Int) * (6179567239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38187051261322083121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanDown) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082F01AtanDown ^ 2) = (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanDown) := pow_two q11EdgeS000G012082F01AtanDown
  have hBridge10 : (q11EdgeS000G012082F01AtanDown ^ 2) = N3.frac (38187051261322083121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81204598041764346152165207654948908567668827049059686864506864767702474761659236930009715573039601 : Int) * (38187051261322083121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3100964148075909935771722839815457282798690621361204039653902370431252336050346591131084215984589220722073759146674721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082F01AtanP5 * (q11EdgeS000G012082F01AtanDown ^ 2)) = N3.frac (3100964148075909935771722839815457282798690621361204039653902370431252336050346591131084215984589220722073759146674721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3100964148075909935771722839815457282798690621361204039653902370431252336050346591131084215984589220722073759146674721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3100964148075909935771722839815457282798690621361204039653902370431252336050346591131084215984589220722073759146674721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082F01AtanP5 * (q11EdgeS000G012082F01AtanDown ^ 2)) = q11EdgeS000G012082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082F01AtanDown ^ 2) 5 q11EdgeS000G012082F01AtanP5 q11EdgeS000G012082F01AtanP6 q11EdgeS000G012082F01AtanP5_exact hBridge19
def q11EdgeS000G012082F01AtanSeries : QI := ⟨((868956426289335121585802072929933982959871156102489126309880890780372405311978340784346804435034036730758077243629077641770470749001905414432608227940734949601 : Rat) / (45045 * 2 ^ 520)), ((868956426429954285034785943125314962235134957159706790865760213560789285853614743737928350862025591159813730397125885265377420080646761277225217212212358588191 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G012082F01AtanShifted : QI := ⟨((868956426289335121585802072929933982959871156102489126309880890780372405311978340784346804435034036730758077243629077641770470749001905414432608227940734949601 : Rat) / (45045 * 2 ^ 520)), ((868956426429954285034785943125314962235134957159706790865760213560789285853614743737928350862025591159813730397125885265377420080646761277225217212212358588191 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G012082F01AtanPositive : QI := ⟨((4615700567172851295536013976596843062620110215489485386519844669268987136169627427236924887681799797126104787150919383582642129482620118245292038552289372980380962980853030557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4615700567175533393242275533159206482454317046559312867946763340028527786746353776481063863362482172015453912072479382260772998970348580349870018762744117590021723264531718499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G012082F01AtanValue : QI := ⟨((1720929324003 : Rat) / 1099511627776), ((1720929324005 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_00e760cf39fb56f0 : q11EdgeS000G012082F01AtanSeries.lo = N3.frac (868956426289335121585802072929933982959871156102489126309880890780372405311978340784346804435034036730758077243629077641770470749001905414432608227940734949601) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc6efe6657e45abf : q11EdgeS000G012082F01AtanSeries.hi = N3.frac (868956426429954285034785943125314962235134957159706790865760213560789285853614743737928350862025591159813730397125885265377420080646761277225217212212358588191) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F01AtanSeries_exact : atser q11EdgeS000G012082F01AtanRatio = q11EdgeS000G012082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G012082F01AtanRatio q11EdgeS000G012082F01AtanDown q11EdgeS000G012082F01AtanUp q11EdgeS000G012082F01AtanH0 q11EdgeS000G012082F01AtanP6 q11EdgeS000G012082F01AtanSeries
    q11EdgeS000G012082F01AtanDown_exact q11EdgeS000G012082F01AtanUp_exact q11EdgeS000G012082F01AtanH0_exact q11EdgeS000G012082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F01AtanDown = N3.frac (6179567239) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G012082F01AtanUp = N3.frac (772445905) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G012082F01AtanH0 = N3.frac (8947401619417985303079269379981414184722566385309753920258031798181074813115315640060527294336992237088808358017177927597173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b1455b8b8ab05a6b
  have hBridge7 : q11EdgeS000G012082F01AtanP6 = N3.frac (3100964148075909935771722839815457282798690621361204039653902370431252336050346591131084215984589220722073759146674721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1d694313eb778db4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (6179567239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6179567239 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G012082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6179567239 : Int) * (8947401619417985303079269379981414184722566385309753920258031798181074813115315640060527294336992237088808358017177927597173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (55291069921530928226292138880588989524801465538662806192778351726660029704935452058462350445150187454111320862752335720613404259815347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanH0) = N3.frac (55291069921530928226292138880588989524801465538662806192778351726660029704935452058462350445150187454111320862752335720613404259815347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6179567239 : Int) * (3100964148075909935771722839815457282798690621361204039653902370431252336050346591131084215984589220722073759146674721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (19162616458763437924209532643511644630586746795860250069039711986821409237598940449148975975648367677246666926164367701681065319 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanP6) = N3.frac (19162616458763437924209532643511644630586746795860250069039711986821409237598940449148975975648367677246666926164367701681065319) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (19162616458763437924209532643511644630586746795860250069039711986821409237598940449148975975648367677246666926164367701681065319 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (19162616458763437924209532643511644630586746795860250069039711986821409237598940449148975975648367677246666926164367701681065319 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanP6) / (13 : Rat)) = N3.frac (19162616458763437924209532643511644630586746795860250069039711986821409237598940449148975975648367677246666926164367701681065319) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((55291069921530928226292138880588989524801465538662806192778351726660029704935452058462350445150187454111320862752335720613404259815347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (19162616458763437924209532643511644630586746795860250069039711986821409237598940449148975975648367677246666926164367701681065319 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (868956426289335121585802072929933982959871156102489126309880890780372405311978340784346804435034036730758077243629077641770470749001905414432608227940734949601 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanH0) - ((q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanP6) / (13 : Rat))) = N3.frac (868956426289335121585802072929933982959871156102489126309880890780372405311978340784346804435034036730758077243629077641770470749001905414432608227940734949601) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((55291069921530928226292138880588989524801465538662806192778351726660029704935452058462350445150187454111320862752335720613404259815347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (19162616458763437924209532643511644630586746795860250069039711986821409237598940449148975975648367677246666926164367701681065319 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (868956426289335121585802073062730915019101780917261187529416588070338560607289873762792008503706402747318734556231481153013658752321307212751676400590517610271 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanH0) + ((q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanP6) / (13 : Rat))) = N3.frac (868956426289335121585802073062730915019101780917261187529416588070338560607289873762792008503706402747318734556231481153013658752321307212751676400590517610271) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((772445905 : Int) * 1099511627776 - (6179567239 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G012082F01AtanUp - q11EdgeS000G012082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((868956426289335121585802073062730915019101780917261187529416588070338560607289873762792008503706402747318734556231481153013658752321307212751676400590517610271 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (868956426429954285034785943125314962235134957159706790865760213560789285853614743737928350862025591159813730397125885265377420080646761277225217212212358588191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanH0) + ((q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G012082F01AtanUp - q11EdgeS000G012082F01AtanDown)) = N3.frac (868956426429954285034785943125314962235134957159706790865760213560789285853614743737928350862025591159813730397125885265377420080646761277225217212212358588191) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G012082F01AtanSeries.lo = N3.frac (868956426289335121585802072929933982959871156102489126309880890780372405311978340784346804435034036730758077243629077641770470749001905414432608227940734949601) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00e760cf39fb56f0
  have hBridge52 : q11EdgeS000G012082F01AtanSeries.hi = N3.frac (868956426429954285034785943125314962235134957159706790865760213560789285853614743737928350862025591159813730397125885265377420080646761277225217212212358588191) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc6efe6657e45abf
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (868956426289335121585802072929933982959871156102489126309880890780372405311978340784346804435034036730758077243629077641770470749001905414432608227940734949601 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (868956426289335121585802072929933982959871156102489126309880890780372405311978340784346804435034036730758077243629077641770470749001905414432608227940734949601 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanH0) - ((q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanP6) / (13 : Rat))) = q11EdgeS000G012082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (868956426429954285034785943125314962235134957159706790865760213560789285853614743737928350862025591159813730397125885265377420080646761277225217212212358588191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (868956426429954285034785943125314962235134957159706790865760213560789285853614743737928350862025591159813730397125885265377420080646761277225217212212358588191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanH0) + ((q11EdgeS000G012082F01AtanDown * q11EdgeS000G012082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G012082F01AtanUp - q11EdgeS000G012082F01AtanDown)) = q11EdgeS000G012082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6803668650678ffa : q11EdgeS000G012082F01AtanShifted.lo = N3.frac (868956426289335121585802072929933982959871156102489126309880890780372405311978340784346804435034036730758077243629077641770470749001905414432608227940734949601) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce12a08b4e0214ae : q11EdgeS000G012082F01AtanShifted.hi = N3.frac (868956426429954285034785943125314962235134957159706790865760213560789285853614743737928350862025591159813730397125885265377420080646761277225217212212358588191) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F01AtanShifted_exact : atanS q11EdgeS000G012082F01AtanReduced = q11EdgeS000G012082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G012082F01AtanReduced q11EdgeS000G012082F01AtanRatio q11EdgeS000G012082F01AtanIndex q11EdgeS000G012082F01AtanSeries q11EdgeS000G012082F01AtanShifted
    q11EdgeS000G012082F01AtanIndex_exact q11EdgeS000G012082F01AtanRatio_exact q11EdgeS000G012082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F01AtanSeries.lo = N3.frac (868956426289335121585802072929933982959871156102489126309880890780372405311978340784346804435034036730758077243629077641770470749001905414432608227940734949601) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00e760cf39fb56f0
  have hBridge5 : q11EdgeS000G012082F01AtanSeries.hi = N3.frac (868956426429954285034785943125314962235134957159706790865760213560789285853614743737928350862025591159813730397125885265377420080646761277225217212212358588191) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc6efe6657e45abf
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (868956426289335121585802072929933982959871156102489126309880890780372405311978340784346804435034036730758077243629077641770470749001905414432608227940734949601 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (868956426289335121585802072929933982959871156102489126309880890780372405311978340784346804435034036730758077243629077641770470749001905414432608227940734949601 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G012082F01AtanSeries.lo) = N3.frac (868956426289335121585802072929933982959871156102489126309880890780372405311978340784346804435034036730758077243629077641770470749001905414432608227940734949601) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (868956426429954285034785943125314962235134957159706790865760213560789285853614743737928350862025591159813730397125885265377420080646761277225217212212358588191 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (868956426429954285034785943125314962235134957159706790865760213560789285853614743737928350862025591159813730397125885265377420080646761277225217212212358588191 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G012082F01AtanSeries.hi) = N3.frac (868956426429954285034785943125314962235134957159706790865760213560789285853614743737928350862025591159813730397125885265377420080646761277225217212212358588191) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G012082F01AtanShifted.lo = N3.frac (868956426289335121585802072929933982959871156102489126309880890780372405311978340784346804435034036730758077243629077641770470749001905414432608227940734949601) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6803668650678ffa
  have hBridge17 : q11EdgeS000G012082F01AtanShifted.hi = N3.frac (868956426429954285034785943125314962235134957159706790865760213560789285853614743737928350862025591159813730397125885265377420080646761277225217212212358588191) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce12a08b4e0214ae
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (868956426289335121585802072929933982959871156102489126309880890780372405311978340784346804435034036730758077243629077641770470749001905414432608227940734949601 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (868956426289335121585802072929933982959871156102489126309880890780372405311978340784346804435034036730758077243629077641770470749001905414432608227940734949601 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G012082F01AtanSeries.lo) = q11EdgeS000G012082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (868956426429954285034785943125314962235134957159706790865760213560789285853614743737928350862025591159813730397125885265377420080646761277225217212212358588191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (868956426429954285034785943125314962235134957159706790865760213560789285853614743737928350862025591159813730397125885265377420080646761277225217212212358588191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G012082F01AtanSeries.hi) = q11EdgeS000G012082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G012082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_32d06efe5e4bf3a8 : q11EdgeS000G012082F01AtanPositive.lo = N3.frac (4615700567172851295536013976596843062620110215489485386519844669268987136169627427236924887681799797126104787150919383582642129482620118245292038552289372980380962980853030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40ba487dde927712 : q11EdgeS000G012082F01AtanPositive.hi = N3.frac (4615700567175533393242275533159206482454317046559312867946763340028527786746353776481063863362482172015453912072479382260772998970348580349870018762744117590021723264531718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082F01AtanPositive_exact : atanP q11EdgeS000G012082F01AtanMagnitude = q11EdgeS000G012082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G012082F01AtanMagnitude q11EdgeS000G012082F01AtanReduced q11EdgeS000G012082F01AtanShifted q11EdgeS000G012082F01AtanPositive
    q11EdgeS000G012082F01AtanReduced_exact q11EdgeS000G012082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F01AtanMagnitude = N3.frac (4883155097913109158181) (27444716825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt7 : (1 : Int) * 27444716825000000000 < (4883155097913109158181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4855710381088109158180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G012082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G012082F01AtanShifted.lo = N3.frac (868956426289335121585802072929933982959871156102489126309880890780372405311978340784346804435034036730758077243629077641770470749001905414432608227940734949601) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6803668650678ffa
  have hBridge24 : q11EdgeS000G012082F01AtanShifted.hi = N3.frac (868956426429954285034785943125314962235134957159706790865760213560789285853614743737928350862025591159813730397125885265377420080646761277225217212212358588191) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce12a08b4e0214ae
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (868956426429954285034785943125314962235134957159706790865760213560789285853614743737928350862025591159813730397125885265377420080646761277225217212212358588191 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4615700567172851295536013976596843062620110215489485386519844669268987136169627427236924887681799797126104787150919383582642129482620118245292038552289372980380962980853030557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082F01AtanShifted.hi) = N3.frac (4615700567172851295536013976596843062620110215489485386519844669268987136169627427236924887681799797126104787150919383582642129482620118245292038552289372980380962980853030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (868956426289335121585802072929933982959871156102489126309880890780372405311978340784346804435034036730758077243629077641770470749001905414432608227940734949601 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4615700567175533393242275533159206482454317046559312867946763340028527786746353776481063863362482172015453912072479382260772998970348580349870018762744117590021723264531718499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082F01AtanShifted.lo) = N3.frac (4615700567175533393242275533159206482454317046559312867946763340028527786746353776481063863362482172015453912072479382260772998970348580349870018762744117590021723264531718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G012082F01AtanPositive.lo = N3.frac (4615700567172851295536013976596843062620110215489485386519844669268987136169627427236924887681799797126104787150919383582642129482620118245292038552289372980380962980853030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32d06efe5e4bf3a8
  have hBridge46 : q11EdgeS000G012082F01AtanPositive.hi = N3.frac (4615700567175533393242275533159206482454317046559312867946763340028527786746353776481063863362482172015453912072479382260772998970348580349870018762744117590021723264531718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40ba487dde927712
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4615700567172851295536013976596843062620110215489485386519844669268987136169627427236924887681799797126104787150919383582642129482620118245292038552289372980380962980853030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4615700567172851295536013976596843062620110215489485386519844669268987136169627427236924887681799797126104787150919383582642129482620118245292038552289372980380962980853030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082F01AtanShifted.hi) = q11EdgeS000G012082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4615700567175533393242275533159206482454317046559312867946763340028527786746353776481063863362482172015453912072479382260772998970348580349870018762744117590021723264531718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4615700567175533393242275533159206482454317046559312867946763340028527786746353776481063863362482172015453912072479382260772998970348580349870018762744117590021723264531718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082F01AtanShifted.lo) = q11EdgeS000G012082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G012082F01AtanValue_exact : atanI q11EdgeS000G012082F01AtanArgument = q11EdgeS000G012082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G012082F01AtanArgument q11EdgeS000G012082F01AtanMagnitude q11EdgeS000G012082F01AtanPositive q11EdgeS000G012082F01AtanValue
    q11EdgeS000G012082F01AtanMagnitude_exact q11EdgeS000G012082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F01AtanArgument = N3.frac (4883155097913109158181) (27444716825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt7 : (0 : Int) * 27444716825000000000 ≤ (4883155097913109158181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4883155097913109158181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G012082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082F01AtanPositive.lo = N3.frac (4615700567172851295536013976596843062620110215489485386519844669268987136169627427236924887681799797126104787150919383582642129482620118245292038552289372980380962980853030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32d06efe5e4bf3a8
  have hBridge10 : q11EdgeS000G012082F01AtanPositive.hi = N3.frac (4615700567175533393242275533159206482454317046559312867946763340028527786746353776481063863362482172015453912072479382260772998970348580349870018762744117590021723264531718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40ba487dde927712
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1720929324003 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4615700567172851295536013976596843062620110215489485386519844669268987136169627427236924887681799797126104787150919383582642129482620118245292038552289372980380962980853030557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1359133159614387791399642041981079246430579212095403143587244138758781212485418132920153773953132843917925748059840007444402818191153601404763459552017004480112748749737951232 rfl
  have hInt13 : (4615700567172851295536013976596843062620110215489485386519844669268987136169627427236924887681799797126104787150919383582642129482620118245292038552289372980380962980853030557 : Int) * 1099511627776 < ((1720929324003 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1589864439039246419295240555890904829801393607184793925258253054759025724695553173574184252223274211259308065670678860527801008231034549196980210953251833919887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G012082F01AtanPositive.lo) = N3.frac (1720929324003) 1099511627776 := root129_rdn_cert (1720929324003 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1720929324005 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4615700567175533393242275533159206482454317046559312867946763340028527786746353776481063863362482172015453912072479382260772998970348580349870018762744117590021723264531718499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1359133175826673544200458043695932045643272016024960945530501942899395714037559204658171360798450016406294398169401743078731617058631213526431087975222208185878453218101428223 rfl
  have hInt17 : (4615700567175533393242275533159206482454317046559312867946763340028527786746353776481063863362482172015453912072479382260772998970348580349870018762744117590021723264531718499 : Int) * 1099511627776 ≤ (1720929324005 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1589864422826960666494424554176052030588700803255236123314995250618411223143412101836166665377957038770939415561117124893472209363556937075312582530046630214121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G012082F01AtanPositive.hi) = N3.frac (1720929324005) 1099511627776 := root129_rup_cert (1720929324005 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G012082F01AtanValue.lo = N3.frac (1720929324003) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G012082F01AtanValue.hi = N3.frac (1720929324005) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1720929324003 : Int) * 1099511627776 = (1720929324003 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G012082F01AtanPositive.lo) = q11EdgeS000G012082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1720929324005 : Int) * 1099511627776 = (1720929324005 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G012082F01AtanPositive.hi) = q11EdgeS000G012082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G012082F01 : EV := ⟨⟨((797490652843 : Rat) / 549755813888), ((1594981305691 : Rat) / 1099511627776)⟩, ⟨((2996327230305 : Rat) / 2199023255552), ((2996327230307 : Rat) / 2199023255552)⟩, ⟨((1720929324003 : Rat) / 1099511627776), ((1720929324005 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G012082F01AtU_exact : edge q11EdgeS000G012082F01U q11EdgeS000G012082Y = q11EdgeS000G012082F01 := by
  refine q11Edge082_exact q11EdgeS000G012082F01U q11EdgeS000G012082Y q11EdgeS000G012082F01LogArgument q11EdgeS000G012082F01AtanArgument q11EdgeS000G012082F01LogValue q11EdgeS000G012082F01AtanValue q11EdgeS000G012082F01
    q11EdgeS000G012082F01LogArgument_exact q11EdgeS000G012082F01AtanArgument_exact q11EdgeS000G012082F01LogValue_exact q11EdgeS000G012082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082F01U = N3.frac (4883155097913109158181) (1250114904365912845000) := rfl
  have hBridge5 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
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
  have hInt17 : 0 < (1250114904365912845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250114904365912844999 rfl
  have hInt18 : (0 : Int) * 1250114904365912845000 ≤ (4883155097913109158181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4883155097913109158181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G012082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250022980873182569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250022980873182568 rfl
  have hInt22 : (0 : Int) * 250022980873182569 ≤ (5488943365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5488943365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G012082F01LogValue.lo = N3.frac (2996327230305) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G012082F01LogValue.hi = N3.frac (2996327230307) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2996327230305 : Int) * (2199023255552 : Int) = (2996327230305 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F01LogValue.lo) = N3.frac (2996327230305) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2996327230307 : Int) * (2199023255552 : Int) = (2996327230307 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F01LogValue.hi) = N3.frac (2996327230307) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G012082F01AtanValue.lo = N3.frac (1720929324003) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G012082F01AtanValue.hi = N3.frac (1720929324005) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2996327230305 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797303974753 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F01LogValue.lo) - (1 : Rat)) = N3.frac (797303974753) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (211463980524062061743707258880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4883155097913109158181 : Int) * (797303974753 : Int) * (211463980524062061743707258880000 : Int) = (299489151453961294403236700569561 : Int) * 1250114904365912845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F01LogValue.lo) - (1 : Rat))) = N3.frac (299489151453961294403236700569561) (211463980524062061743707258880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295362104395010629169053696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5488943365000000 : Int) * (1720929324003 : Int) * (4295362104395010629169053696 : Int) = (147595056165940657657734375 : Int) * 250022980873182569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G012082Y * q11EdgeS000G012082F01AtanValue.lo) = N3.frac (147595056165940657657734375) (4295362104395010629169053696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (211463980524062061743707258880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295362104395010629169053696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2749031746812806802668194365440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((299489151453961294403236700569561 : Int) * 4295362104395010629169053696 + (147595056165940657657734375 : Int) * 211463980524062061743707258880000) * (2749031746812806802668194365440000 : Int) = (3987819804847698848143027107404293 : Int) * 211463980524062061743707258880000 * 4295362104395010629169053696 := rfl
  have hBridge57 : ((q11EdgeS000G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F01AtanValue.lo)) = N3.frac (3987819804847698848143027107404293) (2749031746812806802668194365440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2996327230307 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797303974755 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F01LogValue.hi) - (1 : Rat)) = N3.frac (797303974755) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (549806349362561360533638873088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4883155097913109158181 : Int) * (797303974755 : Int) * (549806349362561360533638873088000 : Int) = (778671793782252627487580665144131 : Int) * 1250114904365912845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F01LogValue.hi) - (1 : Rat))) = N3.frac (778671793782252627487580665144131) (549806349362561360533638873088000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295362104395010629169053696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5488943365000000 : Int) * (1720929324005 : Int) * (4295362104395010629169053696 : Int) = (147595056166112187137890625 : Int) * 250022980873182569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G012082Y * q11EdgeS000G012082F01AtanValue.hi) = N3.frac (147595056166112187137890625) (4295362104395010629169053696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (549806349362561360533638873088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295362104395010629169053696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (549806349362561360533638873088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((778671793782252627487580665144131 : Int) * 4295362104395010629169053696 + (147595056166112187137890625 : Int) * 549806349362561360533638873088000) * (549806349362561360533638873088000 : Int) = (797563960971514987441230665144131 : Int) * 549806349362561360533638873088000 * 4295362104395010629169053696 := rfl
  have hBridge77 : ((q11EdgeS000G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F01AtanValue.hi)) = N3.frac (797563960971514987441230665144131) (549806349362561360533638873088000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2749031746812806802668194365440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1594981305686 : Int) * 2749031746812806802668194365440000 ≤ (3987819804847698848143027107404293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1708053143400372112667544668602368 rfl
  have hInt80 : (3987819804847698848143027107404293 : Int) * 1099511627776 < ((1594981305686 : Int)+1) * 2749031746812806802668194365440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1040978603412434690000649696837631 rfl
  have hBridge81 : (rdn ((q11EdgeS000G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F01AtanValue.lo))) = N3.frac (1594981305686) 1099511627776 := root129_rdn_cert (1594981305686 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (549806349362561360533638873088000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1594981305691 : Int)-1) * 549806349362561360533638873088000 < (797563960971514987441230665144131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314160183601560804472219192262655 rfl
  have hInt84 : (797563960971514987441230665144131 : Int) * 1099511627776 ≤ (1594981305691 : Int) * 549806349362561360533638873088000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 235646165761000556061419680825344 rfl
  have hBridge85 : (rup ((q11EdgeS000G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F01AtanValue.hi))) = N3.frac (1594981305691) 1099511627776 := root129_rup_cert (1594981305691 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G012082F01.g.lo = N3.frac (797490652843) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1594981305686 : Int) * 549755813888 = (797490652843 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F01AtanValue.lo))) = q11EdgeS000G012082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G012082F01.g.hi = N3.frac (1594981305691) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1594981305691 : Int) * 1099511627776 = (1594981305691 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082F01AtanValue.hi))) = q11EdgeS000G012082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G012082F01.l.lo = N3.frac (2996327230305) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2996327230305 : Int) * 2199023255552 = (2996327230305 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F01LogValue.lo) = q11EdgeS000G012082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G012082F01.l.hi = N3.frac (2996327230307) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2996327230307 : Int) * 2199023255552 = (2996327230307 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082F01LogValue.hi) = q11EdgeS000G012082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G012082F01.a.lo = N3.frac (1720929324003) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1720929324003 : Int) * 1099511627776 = (1720929324003 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G012082F01AtanValue.lo = q11EdgeS000G012082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G012082F01.a.hi = N3.frac (1720929324005) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1720929324005 : Int) * 1099511627776 = (1720929324005 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G012082F01AtanValue.hi = q11EdgeS000G012082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G012082F01_exact : edge (q11EdgeS000G012082X + frequencyEdge 1) q11EdgeS000G012082Y = q11EdgeS000G012082F01 := by
  rw [q11EdgeS000G012082F01U_exact]
  exact q11EdgeS000G012082F01AtU_exact

end Li2Lean.P0.Q11Data
end
